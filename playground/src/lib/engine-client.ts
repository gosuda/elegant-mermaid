import {
  CALL_TIMEOUT_MS,
  type EngineId,
  type FromWorker,
  LOAD_TIMEOUT_MS,
  type Op,
  RENDER_BATCH_OPS,
  type RenderBatchOp,
  type ToWorker,
} from './protocol';

export type EngineState = 'idle' | 'loading' | 'ready' | 'error';

export interface EngineSnapshot {
  state: EngineState;
  loaded: number;
  total: number | null;
  message: string;
  busy: boolean;
}

export interface WorkerLike {
  postMessage(message: ToWorker): void;
  terminate(): void;
  onmessage: ((event: MessageEvent<FromWorker>) => void) | null;
  onerror: ((event: ErrorEvent) => void) | null;
}

export interface EngineClientOptions {
  id: EngineId;
  createWorker: () => WorkerLike;
  loader: string;
  wasm: string;
  timeoutMs?: number;
  callTimeoutMs?: number;
}

export interface CallOptions {
  signal?: AbortSignal;
  direct?: boolean;
}

export class SupersededCallError extends Error {
  readonly superseded = true;
  readonly revision: number;
  readonly nextRevision: number;

  constructor(revision: number, nextRevision: number) {
    super(`revision ${revision} was superseded by revision ${nextRevision}`);
    this.name = 'SupersededCallError';
    this.revision = revision;
    this.nextRevision = nextRevision;
  }
}

export class CancelledCallError extends Error {
  readonly cancelled = true;

  constructor(message = 'the call was cancelled') {
    super(message);
    this.name = 'CancelledCallError';
  }
}

export function isSupersededError(error: unknown): error is SupersededCallError {
  return error instanceof SupersededCallError;
}

export function isCancelledError(error: unknown): error is CancelledCallError {
  return error instanceof CancelledCallError;
}

interface PendingCall {
  id: number;
  workerToken: number;
  revision: number;
  renderBatch: boolean;
  started: boolean;
  timer: ReturnType<typeof setTimeout> | null;
  detachAbort: (() => void) | null;
  resolve(response: string): void;
  reject(error: Error): void;
}

interface QueuedCall {
  op: Op;
  source: string;
  optionsJson: string;
  revision: number;
  signal: AbortSignal | undefined;
  detachAbort: (() => void) | null;
  resolve(response: string): void;
  reject(error: Error): void;
}

type Listener = (snapshot: EngineSnapshot) => void;

export const IDLE_SNAPSHOT: EngineSnapshot = { state: 'idle', loaded: 0, total: null, message: '', busy: false };

function isRenderBatchOp(op: Op): op is RenderBatchOp {
  return (RENDER_BATCH_OPS as readonly string[]).includes(op);
}

function formatDuration(ms: number): string {
  if (ms >= 1_000 && ms % 1_000 === 0) {
    return `${Math.round(ms / 1_000)} seconds`;
  }
  if (ms >= 1_000) {
    return `${(ms / 1_000).toFixed(1)} seconds`;
  }
  return `${ms} ms`;
}

function abortReason(signal: AbortSignal): CancelledCallError {
  const reason = signal.reason;
  if (reason instanceof CancelledCallError) {
    return reason;
  }
  if (reason instanceof Error) {
    return new CancelledCallError(reason.message);
  }
  return new CancelledCallError();
}

export class EngineClient {
  readonly id: EngineId;
  readonly #createWorker: () => WorkerLike;
  readonly #loader: string;
  readonly #wasm: string;
  readonly #timeoutMs: number;
  readonly #callTimeoutMs: number;
  readonly #listeners = new Set<Listener>();
  readonly #pending = new Map<number, PendingCall>();
  readonly #activeBatchIds = new Set<number>();
  #snapshot: EngineSnapshot = IDLE_SNAPSHOT;
  #worker: WorkerLike | null = null;
  #workerToken = 0;
  #timer: ReturnType<typeof setTimeout> | null = null;
  #ackTimer: ReturnType<typeof setTimeout> | null = null;
  #ackCallId: number | null = null;
  #activeRevision: number | null = null;
  #queuedBatch: { revision: number; calls: QueuedCall[] } | null = null;
  #nextCall = 1;

  constructor(options: EngineClientOptions) {
    this.id = options.id;
    this.#createWorker = options.createWorker;
    this.#loader = options.loader;
    this.#wasm = options.wasm;
    this.#timeoutMs = options.timeoutMs ?? LOAD_TIMEOUT_MS;
    this.#callTimeoutMs = options.callTimeoutMs ?? options.timeoutMs ?? CALL_TIMEOUT_MS;
  }

  get snapshot(): EngineSnapshot {
    return this.#snapshot;
  }

  get busy(): boolean {
    return this.#pending.size > 0 || this.#queuedBatch !== null;
  }

  subscribe(listener: Listener): () => void {
    this.#listeners.add(listener);
    return () => {
      this.#listeners.delete(listener);
    };
  }

  start(): void {
    if (this.#snapshot.state === 'idle') {
      this.#begin();
    }
  }

  retry(): void {
    if (this.#snapshot.state === 'error') {
      this.#begin();
    }
  }

  restart(): void {
    if (this.#snapshot.state !== 'idle') {
      this.#rejectAll('the engine restarted');
      this.#begin();
    }
  }

  stop(message = 'stopped before completion'): void {
    if (this.#snapshot.state === 'loading' || (this.#snapshot.state === 'ready' && this.busy)) {
      this.#fail(message);
    }
  }

  call(op: Op, source: string, optionsJson: string, revision: number, options?: CallOptions): Promise<string> {
    const worker = this.#worker;
    if (this.#snapshot.state !== 'ready' || worker === null) {
      return Promise.reject(new Error('the engine is not ready'));
    }
    const signal = options?.signal;
    if (signal?.aborted) {
      return Promise.reject(abortReason(signal));
    }

    const renderBatch = options?.direct !== true && isRenderBatchOp(op);
    return new Promise<string>((rawResolve, rawReject) => {
      let settled = false;
      const resolve = (value: string): void => {
        if (!settled) {
          settled = true;
          rawResolve(value);
        }
      };
      const reject = (error: Error): void => {
        if (!settled) {
          settled = true;
          rawReject(error);
        }
      };

      if (!renderBatch) {
        this.#dispatchToWorker(
          worker,
          this.#workerToken,
          op,
          source,
          optionsJson,
          revision,
          false,
          signal,
          resolve,
          reject,
        );
        return;
      }

      if (this.#activeRevision === null || this.#activeRevision === revision) {
        this.#activeRevision = revision;
        this.#dispatchToWorker(
          worker,
          this.#workerToken,
          op,
          source,
          optionsJson,
          revision,
          true,
          signal,
          resolve,
          reject,
        );
        return;
      }

      if (revision < this.#activeRevision) {
        reject(new SupersededCallError(revision, this.#activeRevision));
        return;
      }

      if (this.#queuedBatch !== null && revision < this.#queuedBatch.revision) {
        reject(new SupersededCallError(revision, this.#queuedBatch.revision));
        return;
      }

      if (this.#queuedBatch !== null && revision > this.#queuedBatch.revision) {
        const previous = this.#queuedBatch;
        this.#queuedBatch = null;
        for (const entry of previous.calls) {
          entry.detachAbort?.();
          entry.reject(new SupersededCallError(previous.revision, revision));
        }
      }

      const queued: QueuedCall = {
        op,
        source,
        optionsJson,
        revision,
        signal,
        detachAbort: null,
        resolve,
        reject,
      };

      if (signal !== undefined) {
        const onAbort = (): void => {
          queued.detachAbort = null;
          if (this.#queuedBatch !== null) {
            const index = this.#queuedBatch.calls.indexOf(queued);
            if (index !== -1) {
              this.#queuedBatch.calls.splice(index, 1);
              if (this.#queuedBatch.calls.length === 0) {
                this.#queuedBatch = null;
              }
            }
          }
          reject(abortReason(signal));
        };
        signal.addEventListener('abort', onAbort, { once: true });
        queued.detachAbort = () => signal.removeEventListener('abort', onAbort);
      }

      if (this.#queuedBatch === null) {
        this.#queuedBatch = { revision, calls: [queued] };
      } else {
        this.#queuedBatch.calls.push(queued);
      }
      this.#syncBusy();
    });
  }

  dispose(): void {
    this.#stopWorker();
    this.#rejectAll('the engine was disposed');
    this.#listeners.clear();
  }

  #dispatchToWorker(
    worker: WorkerLike,
    workerToken: number,
    op: Op,
    source: string,
    optionsJson: string,
    revision: number,
    renderBatch: boolean,
    signal: AbortSignal | undefined,
    resolve: (response: string) => void,
    reject: (error: Error) => void,
  ): void {
    if (signal?.aborted) {
      reject(abortReason(signal));
      if (renderBatch && this.#activeBatchIds.size === 0) {
        this.#activeRevision = null;
        this.#flushQueuedBatch();
      }
      return;
    }

    const id = this.#nextCall++;
    const pending: PendingCall = {
      id,
      workerToken,
      revision,
      renderBatch,
      started: false,
      timer: null,
      detachAbort: null,
      resolve,
      reject,
    };

    if (signal !== undefined) {
      const onAbort = (): void => {
        const active = this.#pending.get(id);
        if (active === undefined) {
          return;
        }
        this.#removePending(active);
        active.reject(abortReason(signal));
        this.#advanceRenderQueue();
      };
      signal.addEventListener('abort', onAbort, { once: true });
      pending.detachAbort = () => signal.removeEventListener('abort', onAbort);
    }

    this.#pending.set(id, pending);
    if (renderBatch) {
      this.#activeBatchIds.add(id);
    }

    try {
      worker.postMessage({ type: 'call', id, revision, op, source, optionsJson });
      this.#scheduleAckWatchdog();
      this.#syncBusy();
    } catch (error) {
      this.#removePending(pending);
      reject(error instanceof Error ? error : new Error(String(error)));
      this.#advanceRenderQueue();
    }
  }

  #flushQueuedBatch(): void {
    const worker = this.#worker;
    if (
      this.#snapshot.state !== 'ready' ||
      worker === null ||
      this.#activeRevision !== null ||
      this.#queuedBatch === null
    ) {
      return;
    }
    const next = this.#queuedBatch;
    this.#queuedBatch = null;
    this.#activeRevision = next.revision;
    const token = this.#workerToken;
    for (const entry of next.calls) {
      entry.detachAbort?.();
      entry.detachAbort = null;
      this.#dispatchToWorker(
        worker,
        token,
        entry.op,
        entry.source,
        entry.optionsJson,
        entry.revision,
        true,
        entry.signal,
        entry.resolve,
        entry.reject,
      );
      if (this.#snapshot.state !== 'ready' || this.#worker !== worker) {
        return;
      }
    }
    if (this.#activeBatchIds.size === 0) {
      this.#activeRevision = null;
    }
  }

  #advanceRenderQueue(): void {
    if (this.#activeRevision !== null && this.#activeBatchIds.size === 0) {
      this.#activeRevision = null;
      this.#flushQueuedBatch();
    }
  }

  #removePending(pending: PendingCall): void {
    this.#pending.delete(pending.id);
    this.#activeBatchIds.delete(pending.id);
    if (pending.timer !== null) {
      clearTimeout(pending.timer);
      pending.timer = null;
    }
    pending.detachAbort?.();
    pending.detachAbort = null;
    this.#scheduleAckWatchdog();
    this.#syncBusy();
  }

  #syncBusy(): void {
    const busy = this.busy;
    if (this.#snapshot.busy !== busy) {
      this.#set({ ...this.#snapshot, busy });
    }
  }

  #scheduleAckWatchdog(): void {
    let next: PendingCall | undefined;
    if (this.#snapshot.state === 'ready') {
      for (const pending of this.#pending.values()) {
        if (!pending.started) {
          next = pending;
          break;
        }
      }
    }
    if (next === undefined) {
      this.#clearAckWatchdog();
      return;
    }
    const id = next.id;
    if (this.#ackCallId === id && this.#ackTimer !== null) {
      return;
    }
    this.#clearAckWatchdog();
    const workerToken = next.workerToken;
    this.#ackCallId = id;
    this.#ackTimer = setTimeout(() => {
      const pending = this.#pending.get(id);
      if (pending !== undefined && !pending.started && this.#workerToken === workerToken && this.#ackCallId === id) {
        this.#fail(`timed out before starting after ${formatDuration(this.#callTimeoutMs)}`);
      }
    }, this.#callTimeoutMs);
  }

  #clearAckWatchdog(): void {
    if (this.#ackTimer !== null) {
      clearTimeout(this.#ackTimer);
      this.#ackTimer = null;
    }
    this.#ackCallId = null;
  }

  #begin(): void {
    this.#stopWorker();
    const worker = this.#createWorker();
    const token = ++this.#workerToken;
    this.#worker = worker;
    this.#set({ state: 'loading', loaded: 0, total: null, message: '', busy: false });
    worker.onmessage = (event) => {
      if (this.#worker === worker && this.#workerToken === token) {
        this.#handle(token, event.data);
      }
    };
    worker.onerror = (event) => {
      if (this.#worker === worker && this.#workerToken === token) {
        this.#fail(event.message || 'the worker stopped with an error');
      }
    };
    this.#timer = setTimeout(() => {
      if (this.#worker === worker && this.#workerToken === token) {
        this.#fail(`timed out after ${formatDuration(this.#timeoutMs)}`);
      }
    }, this.#timeoutMs);
    worker.postMessage({ type: 'init', engine: this.id, loader: this.#loader, wasm: this.#wasm });
  }

  #handle(token: number, message: FromWorker): void {
    switch (message.type) {
      case 'progress':
        if (this.#snapshot.state === 'loading') {
          this.#set({ ...this.#snapshot, loaded: message.loaded, total: message.total });
        }
        return;
      case 'ready':
        this.#clearTimer();
        this.#set({ ...this.#snapshot, state: 'ready', message: '' });
        return;
      case 'failed':
        this.#fail(message.message);
        return;
      case 'call-started': {
        const pending = this.#pending.get(message.id);
        if (
          pending === undefined ||
          pending.workerToken !== token ||
          pending.revision !== message.revision ||
          pending.started
        ) {
          return;
        }
        pending.started = true;
        this.#scheduleAckWatchdog();
        const id = pending.id;
        pending.timer = setTimeout(() => {
          if (this.#workerToken === token && this.#pending.has(id)) {
            this.#fail(`timed out after ${formatDuration(this.#callTimeoutMs)}`);
          }
        }, this.#callTimeoutMs);
        return;
      }
      case 'result': {
        const pending = this.#pending.get(message.id);
        if (pending === undefined || pending.workerToken !== token || pending.revision !== message.revision) {
          return;
        }
        this.#removePending(pending);
        pending.resolve(message.response);
        this.#advanceRenderQueue();
        return;
      }
      case 'call-failed': {
        const pending = this.#pending.get(message.id);
        if (pending === undefined || pending.workerToken !== token || pending.revision !== message.revision) {
          return;
        }
        this.#removePending(pending);
        pending.reject(new Error(message.message));
        this.#advanceRenderQueue();
        return;
      }
    }
  }

  #fail(message: string): void {
    this.#stopWorker();
    this.#rejectAll(message);
    this.#set({ state: 'error', loaded: 0, total: null, message, busy: false });
  }

  #stopWorker(): void {
    this.#clearTimer();
    this.#workerToken += 1;
    const worker = this.#worker;
    this.#worker = null;
    if (worker !== null) {
      worker.onmessage = null;
      worker.onerror = null;
      worker.terminate();
    }
  }

  #clearTimer(): void {
    if (this.#timer !== null) {
      clearTimeout(this.#timer);
      this.#timer = null;
    }
  }

  #rejectAll(message: string): void {
    this.#clearAckWatchdog();
    const pending = [...this.#pending.values()];
    this.#pending.clear();
    this.#activeBatchIds.clear();
    this.#activeRevision = null;
    const queued = this.#queuedBatch;
    this.#queuedBatch = null;

    for (const entry of pending) {
      if (entry.timer !== null) {
        clearTimeout(entry.timer);
        entry.timer = null;
      }
      entry.detachAbort?.();
      entry.detachAbort = null;
      entry.reject(new Error(message));
    }
    if (queued !== null) {
      for (const entry of queued.calls) {
        entry.detachAbort?.();
        entry.detachAbort = null;
        entry.reject(new Error(message));
      }
    }
  }

  #set(snapshot: EngineSnapshot): void {
    this.#snapshot = snapshot;
    for (const listener of this.#listeners) {
      listener(snapshot);
    }
  }
}
