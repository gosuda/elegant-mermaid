import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest';
import {
  EngineClient,
  type EngineSnapshot,
  isCancelledError,
  isSupersededError,
  type WorkerLike,
} from './engine-client';
import type { FromWorker, ToWorker } from './protocol';

class FakeWorker implements WorkerLike {
  sent: ToWorker[] = [];
  terminated = false;
  onmessage: ((event: MessageEvent<FromWorker>) => void) | null = null;
  onerror: ((event: ErrorEvent) => void) | null = null;
  postMessage(message: ToWorker): void {
    this.sent.push(message);
  }
  terminate(): void {
    this.terminated = true;
  }
  emit(message: FromWorker): void {
    this.onmessage?.({ data: message } as MessageEvent<FromWorker>);
  }
}

function setup(timeoutMs?: number, callTimeoutMs?: number) {
  const workers: FakeWorker[] = [];
  const client = new EngineClient({
    id: 'go',
    createWorker: () => {
      const worker = new FakeWorker();
      workers.push(worker);
      return worker;
    },
    loader: '/wasm/wasm_exec.js',
    wasm: '/wasm/emd-go.wasm',
    timeoutMs,
    callTimeoutMs,
  });
  const states: EngineSnapshot[] = [];
  client.subscribe((snapshot) => states.push(snapshot));
  return { client, workers, states };
}

describe('EngineClient', () => {
  beforeEach(() => {
    vi.useFakeTimers();
  });
  afterEach(() => {
    vi.useRealTimers();
  });

  it('starts idle and sends its built URLs as the first message', () => {
    const { client, workers } = setup();
    expect(client.snapshot.state).toBe('idle');
    client.start();
    expect(client.snapshot.state).toBe('loading');
    expect(workers[0]?.sent[0]).toEqual({
      type: 'init',
      engine: 'go',
      loader: '/wasm/wasm_exec.js',
      wasm: '/wasm/emd-go.wasm',
    });
  });

  it('records progress with a total or null and becomes ready', () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'progress', loaded: 10, total: 100 });
    expect(client.snapshot).toMatchObject({ state: 'loading', loaded: 10, total: 100 });
    workers[0]?.emit({ type: 'progress', loaded: 50, total: null });
    expect(client.snapshot).toMatchObject({ loaded: 50, total: null });
    workers[0]?.emit({ type: 'ready' });
    expect(client.snapshot.state).toBe('ready');
    vi.advanceTimersByTime(60_000);
    expect(client.snapshot.state).toBe('ready');
  });

  it('answers a call with the reply carrying the same id and revision', async () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });
    const answer = client.call('check', 'src', '{}', 7);
    const sent = workers[0]?.sent[1];
    expect(sent).toMatchObject({ type: 'call', revision: 7, op: 'check', source: 'src', optionsJson: '{}' });
    if (sent?.type !== 'call') {
      throw new Error('expected a call message');
    }
    workers[0]?.emit({ type: 'result', id: sent.id, revision: 7, response: '{"ok":true}' });
    await expect(answer).resolves.toBe('{"ok":true}');
  });

  it.each([
    { state: 'missing', source: 'src', revision: 3, response: '{"ok":true}' },
    { state: 'undefined', source: 'source', revision: 1, response: 'answer' },
  ])('answers a call when Promise.withResolvers is $state', async ({ state, source, revision, response }) => {
    const descriptor = Object.getOwnPropertyDescriptor(Promise, 'withResolvers');
    let client: EngineClient | undefined;
    try {
      if (state === 'missing') {
        Reflect.deleteProperty(Promise, 'withResolvers');
      } else {
        Object.defineProperty(Promise, 'withResolvers', { configurable: true, value: undefined });
      }
      const fixture = setup();
      client = fixture.client;
      const { workers } = fixture;
      client.start();
      workers[0]?.emit({ type: 'ready' });
      const answer = client.call('check', source, '{}', revision);
      const sent = workers[0]?.sent[1];
      if (sent?.type !== 'call') {
        throw new Error('expected a call message');
      }
      workers[0]?.emit({ type: 'result', id: sent.id, revision, response });
      await expect(answer).resolves.toBe(response);
    } finally {
      if (descriptor === undefined) {
        Reflect.deleteProperty(Promise, 'withResolvers');
      } else {
        Object.defineProperty(Promise, 'withResolvers', descriptor);
      }
      client?.dispose();
    }
  });

  it('publishes busy state for direct engine work', async () => {
    const { client, workers, states } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });
    const answer = client.call('fix', 'source', '{}', 1, { direct: true });
    expect(client.snapshot.busy).toBe(true);
    expect(states.at(-1)?.busy).toBe(true);
    const sent = workers[0]?.sent[1];
    if (sent?.type !== 'call') {
      throw new Error('expected a call message');
    }
    workers[0]?.emit({ type: 'call-started', id: sent.id, revision: 1 });
    workers[0]?.emit({ type: 'result', id: sent.id, revision: 1, response: '{"ok":true}' });
    await expect(answer).resolves.toBe('{"ok":true}');
    expect(client.snapshot.busy).toBe(false);
    expect(states.at(-1)?.busy).toBe(false);
  });

  it('stopping direct engine work settles the request as rejected', async () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });
    const answer = client.call('fix', 'source', '{}', 1, { direct: true });
    expect(client.snapshot.busy).toBe(true);
    client.stop('stopped before completion');
    await expect(answer).rejects.toThrow('stopped before completion');
    expect(client.snapshot).toMatchObject({ state: 'error', busy: false });
    expect(workers[0]?.terminated).toBe(true);
  });

  it('rejects a call that the worker reports as failed', async () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });
    const answer = client.call('layout', 's', '{}', 1);
    const sent = workers[0]?.sent[1];
    if (sent?.type !== 'call') {
      throw new Error('expected a call message');
    }
    workers[0]?.emit({ type: 'call-failed', id: sent.id, revision: 1, message: 'boom' });
    await expect(answer).rejects.toThrow('boom');
  });

  it('ignores a reply whose revision does not match the request', async () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });
    let settled = false;
    const answer = client.call('layout', 'src', '{}', 1).finally(() => {
      settled = true;
    });
    const sent = workers[0]?.sent[1];
    if (sent?.type !== 'call') {
      throw new Error('expected a call message');
    }
    workers[0]?.emit({ type: 'result', id: sent.id, revision: 2, response: 'wrong revision' });
    await Promise.resolve();
    expect(settled).toBe(false);
    workers[0]?.emit({ type: 'result', id: sent.id, revision: 1, response: 'right revision' });
    await expect(answer).resolves.toBe('right revision');
  });

  it('bounds rapid render edits to one active batch and one replaceable pending revision while keeping explicit edits separate', async () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });

    const first = client.call('layout', 'rev-1', '{}', 1);
    const superseded: unknown[] = [];
    const intermediate = Array.from({ length: 19 }, (_, index) =>
      client.call('layout', `rev-${index + 2}`, '{}', index + 2).catch((error) => {
        superseded.push(error);
        return 'superseded';
      }),
    );
    const latest = client.call('layout', 'rev-21', '{}', 21);
    const explicitFix = client.call('fix', 'A -> B', '{}', 21);

    const postedCalls = () => workers[0]?.sent.filter((entry) => entry.type === 'call') ?? [];
    expect(postedCalls().map((entry) => (entry.type === 'call' ? `${entry.op}:${entry.revision}` : ''))).toEqual([
      'layout:1',
      'fix:21',
    ]);
    expect(await Promise.all(intermediate)).toEqual(Array.from({ length: 19 }, () => 'superseded'));
    expect(superseded).toHaveLength(19);
    expect(superseded.every((error) => isSupersededError(error))).toBe(true);

    const fixMsg = postedCalls()[1];
    if (fixMsg?.type !== 'call') {
      throw new Error('expected fix call');
    }
    workers[0]?.emit({ type: 'result', id: fixMsg.id, revision: 21, response: '{"ok":true,"applied":1}' });
    await expect(explicitFix).resolves.toBe('{"ok":true,"applied":1}');

    const firstMsg = postedCalls()[0];
    if (firstMsg?.type !== 'call') {
      throw new Error('expected first layout call');
    }
    workers[0]?.emit({ type: 'result', id: firstMsg.id, revision: 1, response: 'layout-1' });
    await expect(first).resolves.toBe('layout-1');

    expect(postedCalls().map((entry) => (entry.type === 'call' ? `${entry.op}:${entry.revision}` : ''))).toEqual([
      'layout:1',
      'fix:21',
      'layout:21',
    ]);
    const latestMsg = postedCalls()[2];
    if (latestMsg?.type !== 'call') {
      throw new Error('expected latest layout call');
    }
    workers[0]?.emit({ type: 'result', id: latestMsg.id, revision: 21, response: 'layout-21' });
    await expect(latest).resolves.toBe('layout-21');
  });

  it('expires a hung call after startup, settles affected calls once, ignores the retired worker, and recovers on retry', async () => {
    const { client, workers } = setup(30_000, 5_000);
    client.start();
    const firstWorker = workers[0];
    const retiredHandle = firstWorker?.onmessage;
    firstWorker?.emit({ type: 'ready' });

    const outcomes: string[] = [];
    const active = client.call('render_svg', 'flowchart LR\n  A --> B', '{}', 1).then(
      (value) => outcomes.push(`resolved:${value}`),
      (error: Error) => outcomes.push(`rejected:${error.message}`),
    );
    const queued = client.call('render_svg', 'flowchart LR\n  A --> C', '{}', 2).then(
      (value) => outcomes.push(`queued-resolved:${value}`),
      (error: Error) => outcomes.push(`queued-rejected:${error.message}`),
    );
    const activeCall = firstWorker?.sent[1];
    if (activeCall?.type !== 'call') {
      throw new Error('expected active call');
    }
    firstWorker?.emit({ type: 'call-started', id: activeCall.id, revision: 1 });

    vi.advanceTimersByTime(4_999);
    expect(client.snapshot.state).toBe('ready');
    vi.advanceTimersByTime(1);
    expect(client.snapshot).toMatchObject({ state: 'error', message: 'timed out after 5 seconds' });
    expect(firstWorker?.terminated).toBe(true);
    await Promise.all([active, queued]);
    expect(outcomes).toEqual(['rejected:timed out after 5 seconds', 'queued-rejected:timed out after 5 seconds']);

    const hungCall = firstWorker?.sent[1];
    if (hungCall?.type === 'call') {
      const lateEvent = {
        data: { type: 'result', id: hungCall.id, revision: 1, response: 'late' },
      } as MessageEvent<FromWorker>;
      retiredHandle?.(lateEvent);
    }
    expect(outcomes).toHaveLength(2);

    client.retry();
    const secondWorker = workers[1];
    secondWorker?.emit({ type: 'ready' });
    const recovered = client.call('render_svg', 'flowchart LR\n  A --> C', '{}', 2);
    const retryCall = secondWorker?.sent[1];
    if (retryCall?.type !== 'call') {
      throw new Error('expected retried call');
    }
    secondWorker?.emit({ type: 'result', id: retryCall.id, revision: 2, response: '<svg/>' });
    await expect(recovered).resolves.toBe('<svg/>');
  });

  it('does not count worker queue time against a waiting operation', async () => {
    const { client, workers } = setup(30_000, 15_000);
    client.start();
    workers[0]?.emit({ type: 'ready' });

    const first = client.call('render_svg', 'first', '{}', 1);
    const second = client.call('render_text', 'second', '{}', 1);
    const firstMsg = workers[0]?.sent[1];
    const secondMsg = workers[0]?.sent[2];
    if (firstMsg?.type !== 'call' || secondMsg?.type !== 'call') {
      throw new Error('expected two call messages');
    }
    workers[0]?.emit({ type: 'call-started', id: firstMsg.id, revision: 1 });

    vi.advanceTimersByTime(12_000);
    workers[0]?.emit({ type: 'result', id: firstMsg.id, revision: 1, response: 'first-output' });
    await expect(first).resolves.toBe('first-output');
    workers[0]?.emit({ type: 'call-started', id: secondMsg.id, revision: 1 });

    vi.advanceTimersByTime(14_999);
    expect(client.snapshot.state).toBe('ready');
    workers[0]?.emit({ type: 'result', id: secondMsg.id, revision: 1, response: 'second-output' });
    await expect(second).resolves.toBe('second-output');
  });

  it('keeps a watchdog for a request the worker never starts', async () => {
    const { client, workers } = setup(30_000, 5_000);
    client.start();
    workers[0]?.emit({ type: 'ready' });

    const answer = client.call('fix', 'source', '{}', 1, { direct: true });
    vi.advanceTimersByTime(4_999);
    expect(client.snapshot.state).toBe('ready');
    vi.advanceTimersByTime(1);
    expect(client.snapshot).toMatchObject({ state: 'error', message: 'timed out before starting after 5 seconds' });
    await expect(answer).rejects.toThrow('timed out before starting after 5 seconds');
  });

  it('does not restart the start watchdog when another request is posted', async () => {
    const { client, workers } = setup(30_000, 5_000);
    client.start();
    workers[0]?.emit({ type: 'ready' });

    const first = client.call('fix', 'first', '{}', 1, { direct: true });
    vi.advanceTimersByTime(4_000);
    const second = client.call('fix', 'second', '{}', 1, { direct: true });
    vi.advanceTimersByTime(999);
    expect(client.snapshot.state).toBe('ready');
    vi.advanceTimersByTime(1);
    expect(client.snapshot).toMatchObject({ state: 'error', message: 'timed out before starting after 5 seconds' });
    await expect(first).rejects.toThrow('timed out before starting after 5 seconds');
    await expect(second).rejects.toThrow('timed out before starting after 5 seconds');
  });

  it('allows healthy long jobs within the call budget and supports explicit cancellation', async () => {
    const { client, workers } = setup(30_000, 15_000);
    client.start();
    workers[0]?.emit({ type: 'ready' });

    const longJob = client.call('layout', 'src', '{}', 1);
    const firstSent = workers[0]?.sent[1];
    if (firstSent?.type !== 'call') {
      throw new Error('expected call');
    }
    workers[0]?.emit({ type: 'call-started', id: firstSent.id, revision: 1 });
    vi.advanceTimersByTime(12_000);
    expect(client.snapshot.state).toBe('ready');
    workers[0]?.emit({ type: 'result', id: firstSent.id, revision: 1, response: '{"canvas":{}}' });
    await expect(longJob).resolves.toBe('{"canvas":{}}');
    vi.advanceTimersByTime(20_000);
    expect(client.snapshot.state).toBe('ready');

    const controller = new AbortController();
    const cancelled = client.call('layout', 'cancel-me', '{}', 2, { signal: controller.signal });
    controller.abort();
    await expect(cancelled).rejects.toSatisfy((error) => isCancelledError(error));
  });

  it('refuses calls before the engine is ready', async () => {
    const { client } = setup();
    await expect(client.call('check', 's', '{}', 1)).rejects.toThrow('not ready');
  });

  it('fails after 30 seconds and terminates the worker', () => {
    const { client, workers } = setup();
    client.start();
    vi.advanceTimersByTime(29_999);
    expect(client.snapshot.state).toBe('loading');
    vi.advanceTimersByTime(1);
    expect(client.snapshot).toMatchObject({ state: 'error', message: 'timed out after 30 seconds' });
    expect(workers[0]?.terminated).toBe(true);
  });

  it('fails when the worker reports a failure or an error event', () => {
    const first = setup();
    first.client.start();
    first.workers[0]?.emit({ type: 'failed', message: 'HTTP 404' });
    expect(first.client.snapshot).toMatchObject({ state: 'error', message: 'HTTP 404' });
    const second = setup();
    second.client.start();
    second.workers[0]?.onerror?.({ message: 'Script error' } as ErrorEvent);
    expect(second.client.snapshot).toMatchObject({ state: 'error', message: 'Script error' });
  });

  it('rejects pending calls when the engine fails', async () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'ready' });
    const answer = client.call('check', 's', '{}', 1);
    workers[0]?.emit({ type: 'failed', message: 'the Go runtime exited' });
    await expect(answer).rejects.toThrow('the Go runtime exited');
  });

  it('retries with a new worker and ignores the old one', () => {
    const { client, workers } = setup();
    client.start();
    workers[0]?.emit({ type: 'failed', message: 'HTTP 500' });
    client.retry();
    expect(workers).toHaveLength(2);
    expect(client.snapshot.state).toBe('loading');
    workers[0]?.emit({ type: 'ready' });
    expect(client.snapshot.state).toBe('loading');
    workers[1]?.emit({ type: 'ready' });
    expect(client.snapshot.state).toBe('ready');
  });

  it('does not retry unless it failed', () => {
    const { client, workers } = setup();
    client.retry();
    client.start();
    client.retry();
    expect(workers).toHaveLength(1);
  });
});
