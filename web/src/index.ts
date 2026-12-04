import { checkOperation, fixOperation, lintOperation, type Runner, renderOperation, versionOperation } from './core.js';
import { MainEngine, WorkerEngine } from './engine.js';
import type {
  CheckResult,
  Engine,
  FixOptions,
  FixResult,
  InitOptions,
  LintConfig,
  RenderOptions,
  RenderResult,
  SvgRenderOptions,
  SvgResult,
  SyncEngine,
  TextRenderOptions,
  TextResult,
} from './types.js';

export type * from './types.js';

const MODULE_FOLDER = new URL('./', import.meta.url);

interface Shared {
  readonly worker: boolean;
  readonly base: string;
  readonly engine: Promise<WorkerEngine | MainEngine>;
}

let shared: Shared | null = null;

function folder(base: string | URL): URL {
  const url = new URL(base, location.href);
  if (!url.pathname.endsWith('/')) {
    url.pathname += '/';
  }
  return url;
}

function start(options: InitOptions | undefined): Promise<WorkerEngine | MainEngine> {
  const worker = options?.worker ?? true;
  const base = folder(options?.base ?? MODULE_FOLDER);
  if (shared !== null) {
    if (options === undefined || (shared.worker === worker && shared.base === base.href)) {
      return shared.engine;
    }
    return Promise.reject(
      new Error(
        `elegant-mermaid: the engine is already initialised with worker ${shared.worker} and base ${shared.base}`,
      ),
    );
  }
  const engine = worker ? WorkerEngine.load(base) : MainEngine.load(base);
  const entry: Shared = { worker, base: base.href, engine };
  shared = entry;
  engine.catch(() => {
    if (shared === entry) {
      shared = null;
    }
  });
  return engine;
}

async function runner(): Promise<Runner> {
  return start(undefined);
}

/**
 * Loads the engine that the module-level functions use, once per page. A later call without
 * options, or with the same options, returns the same engine; other options reject.
 * With `worker: false` the engine runs on the main thread and its methods answer synchronously.
 */
export function init(options: InitOptions & { readonly worker: false }): Promise<SyncEngine>;
export function init(options?: InitOptions & { readonly worker?: true | undefined }): Promise<Engine>;
export function init(options?: InitOptions): Promise<Engine | SyncEngine>;
export function init(options?: InitOptions): Promise<Engine | SyncEngine> {
  return start(options);
}

/** Renders the source as SVG, or as text with `format: 'text'`; the output equals `emd render` byte for byte. */
export function render(source: string, options?: SvgRenderOptions): Promise<SvgResult>;
export function render(source: string, options: TextRenderOptions): Promise<TextResult>;
export function render(source: string, options?: RenderOptions): Promise<RenderResult>;
export async function render(source: string, options?: RenderOptions): Promise<RenderResult> {
  return (await runner()).run(renderOperation(options), source);
}

/** Returns the diagnostics of `emd check`. */
export async function check(source: string): Promise<CheckResult> {
  return (await runner()).run(checkOperation, source);
}

/** Returns the diagnostics of `emd lint` under the `lint` object of an `emd.json` file. */
export async function lint(source: string, config?: LintConfig): Promise<CheckResult> {
  return (await runner()).run(lintOperation(config), source);
}

/** Applies the safe fixes, and the unsafe fixes too with `unsafe: true`, as `emd lint --fix`. */
export async function fix(source: string, options?: FixOptions): Promise<FixResult> {
  return (await runner()).run(fixOperation(options), source);
}

/** Returns the engine version, such as `emd 0.1.0`. */
export async function version(): Promise<string> {
  return (await runner()).run(versionOperation, '');
}
