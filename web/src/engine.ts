import { type Bindings, loadBindings } from './bindings.js';
import {
  checkOperation,
  decode,
  fixOperation,
  lintOperation,
  type Operation,
  type Runner,
  renderOperation,
  versionOperation,
} from './core.js';
import type { FromWorker, ToWorker } from './protocol.js';
import type {
  CheckResult,
  Engine,
  FixOptions,
  FixResult,
  LintConfig,
  RenderOptions,
  RenderResult,
  SvgRenderOptions,
  SvgResult,
  SyncEngine,
  TextRenderOptions,
  TextResult,
} from './types.js';

export class MainEngine implements SyncEngine, Runner {
  readonly #bindings: Bindings;

  private constructor(bindings: Bindings) {
    this.#bindings = bindings;
  }

  static async load(base: URL): Promise<MainEngine> {
    return new MainEngine(await loadBindings(base));
  }

  run<T>(operation: Operation<T>, source: string): T {
    return decode(operation, this.#bindings.emdCall(operation.op, source, operation.options));
  }

  render(source: string, options?: SvgRenderOptions): SvgResult;
  render(source: string, options: TextRenderOptions): TextResult;
  render(source: string, options?: RenderOptions): RenderResult;
  render(source: string, options?: RenderOptions): RenderResult {
    return this.run(renderOperation(options), source);
  }

  check(source: string): CheckResult {
    return this.run(checkOperation, source);
  }

  lint(source: string, config?: LintConfig): CheckResult {
    return this.run(lintOperation(config), source);
  }

  fix(source: string, options?: FixOptions): FixResult {
    return this.run(fixOperation(options), source);
  }

  version(): string {
    return this.run(versionOperation, '');
  }
}

interface Pending {
  readonly resolve: (response: string) => void;
  readonly reject: (error: Error) => void;
}

interface Spawned {
  readonly worker: Worker;
  /** The `blob:` URL that wraps a cross-origin worker module, revoked once the worker started. */
  readonly wrapper: string | null;
}

/**
 * A worker must share the page origin, so a module served from another origin, such as a CDN,
 * starts through a same-origin `blob:` module that imports it.
 */
function spawn(url: URL): Spawned {
  const options: WorkerOptions = { type: 'module', name: 'elegant-mermaid' };
  if (url.origin === location.origin) {
    return { worker: new Worker(url, options), wrapper: null };
  }
  const wrapper = URL.createObjectURL(new Blob([`import ${JSON.stringify(url.href)};\n`], { type: 'text/javascript' }));
  return { worker: new Worker(wrapper, options), wrapper };
}

export class WorkerEngine implements Engine, Runner {
  readonly #worker: Worker;
  readonly #pending = new Map<number, Pending>();
  #next = 1;
  #failure: Error | null = null;

  private constructor(worker: Worker) {
    this.#worker = worker;
  }

  static load(base: URL): Promise<WorkerEngine> {
    return new Promise((resolve, reject) => {
      const { worker, wrapper } = spawn(new URL('worker.js', base));
      const engine = new WorkerEngine(worker);
      let starting = true;
      engine.#listen((failure) => {
        if (!starting) {
          return;
        }
        starting = false;
        if (wrapper !== null) {
          URL.revokeObjectURL(wrapper);
        }
        if (failure === null) {
          resolve(engine);
        } else {
          reject(failure);
        }
      });
      engine.#post({ type: 'init', base: base.href });
    });
  }

  #listen(started: (failure: Error | null) => void): void {
    this.#worker.onmessage = (event: MessageEvent<FromWorker>) => {
      const message = event.data;
      switch (message.type) {
        case 'ready':
          started(null);
          return;
        case 'failed':
          started(this.#fail(message.message));
          return;
        case 'result':
          this.#take(message.id)?.resolve(message.response);
          return;
        case 'error':
          this.#take(message.id)?.reject(new Error(message.message));
          return;
      }
    };
    this.#worker.onerror = (event) => {
      event.preventDefault();
      started(this.#fail(event.message === '' ? 'the elegant-mermaid worker failed to start' : event.message));
    };
  }

  #fail(message: string): Error {
    const failure = new Error(`elegant-mermaid: ${message}`);
    this.#failure = failure;
    this.#worker.terminate();
    for (const pending of this.#pending.values()) {
      pending.reject(failure);
    }
    this.#pending.clear();
    return failure;
  }

  #take(id: number): Pending | undefined {
    const pending = this.#pending.get(id);
    this.#pending.delete(id);
    return pending;
  }

  #post(message: ToWorker): void {
    this.#worker.postMessage(message);
  }

  run<T>(operation: Operation<T>, source: string): Promise<T> {
    if (this.#failure !== null) {
      return Promise.reject(this.#failure);
    }
    const id = this.#next;
    this.#next += 1;
    return new Promise<string>((resolve, reject) => {
      this.#pending.set(id, { resolve, reject });
      this.#post({ type: 'call', id, op: operation.op, source, options: operation.options });
    }).then((raw) => decode(operation, raw));
  }

  render(source: string, options?: SvgRenderOptions): Promise<SvgResult>;
  render(source: string, options: TextRenderOptions): Promise<TextResult>;
  render(source: string, options?: RenderOptions): Promise<RenderResult>;
  render(source: string, options?: RenderOptions): Promise<RenderResult> {
    return this.run(renderOperation(options), source);
  }

  check(source: string): Promise<CheckResult> {
    return this.run(checkOperation, source);
  }

  lint(source: string, config?: LintConfig): Promise<CheckResult> {
    return this.run(lintOperation(config), source);
  }

  fix(source: string, options?: FixOptions): Promise<FixResult> {
    return this.run(fixOperation(options), source);
  }

  version(): Promise<string> {
    return this.run(versionOperation, '');
  }
}
