import type {
  CheckResult,
  Diagnostic,
  FixOptions,
  FixResult,
  LintConfig,
  RenderOptions,
  RenderResult,
} from './types.js';

export type Op = 'check' | 'lint' | 'fix' | 'render_svg' | 'render_text' | 'version';

export interface EngineResponse {
  readonly ok: boolean;
  readonly output: string;
  readonly diagnostics: readonly Diagnostic[];
  readonly applied: number;
}

/** One `emdCall` request and the reader that turns its response into a public result. */
export interface Operation<T> {
  readonly op: Op;
  readonly options: string;
  readonly read: (response: EngineResponse) => T;
}

/** An engine as the module-level functions use it. */
export interface Runner {
  run<T>(operation: Operation<T>, source: string): T | Promise<T>;
}

const INVALID_OPTION = 'invalid option: ';

function readCheck(response: EngineResponse): CheckResult {
  return { ok: response.ok, diagnostics: response.diagnostics };
}

export const checkOperation: Operation<CheckResult> = { op: 'check', options: '{}', read: readCheck };

export const versionOperation: Operation<string> = {
  op: 'version',
  options: '{}',
  read: (response) => response.output.trimEnd(),
};

export function renderOperation(options: RenderOptions = {}): Operation<RenderResult> {
  if (options.format === 'text') {
    return {
      op: 'render_text',
      options: JSON.stringify({ theme: options.theme, charset: options.charset, max_width: options.maxWidth }),
      read: (response) => ({
        ok: response.ok,
        format: 'text',
        text: response.output,
        diagnostics: response.diagnostics,
      }),
    };
  }
  return {
    op: 'render_svg',
    options: JSON.stringify({ theme: options.theme, background: options.background, max_width: options.maxWidth }),
    read: (response) => ({ ok: response.ok, format: 'svg', svg: response.output, diagnostics: response.diagnostics }),
  };
}

function lintObject(config: LintConfig | undefined): LintConfig | undefined {
  return config === undefined ? undefined : { select: config.select, ignore: config.ignore, severity: config.severity };
}

export function lintOperation(config?: LintConfig): Operation<CheckResult> {
  return { op: 'lint', options: JSON.stringify({ lint: lintObject(config) }), read: readCheck };
}

export function fixOperation(options?: FixOptions): Operation<FixResult> {
  return {
    op: 'fix',
    options: JSON.stringify({ lint: lintObject(options), max: options?.unsafe === true ? 'unsafe' : undefined }),
    read: (response) => ({ source: response.output, applied: response.applied, diagnostics: response.diagnostics }),
  };
}

function parseResponse(raw: string): EngineResponse {
  const value: unknown = JSON.parse(raw);
  if (
    typeof value === 'object' &&
    value !== null &&
    'ok' in value &&
    typeof value.ok === 'boolean' &&
    'output' in value &&
    typeof value.output === 'string' &&
    'diagnostics' in value &&
    Array.isArray(value.diagnostics) &&
    'applied' in value &&
    typeof value.applied === 'number'
  ) {
    return { ok: value.ok, output: value.output, diagnostics: value.diagnostics, applied: value.applied };
  }
  throw new Error('elegant-mermaid: the engine returned a malformed response');
}

/** Reads an `emdCall` response; a rejected option throws, because no result describes it. */
export function decode<T>(operation: Operation<T>, raw: string): T {
  const response = parseResponse(raw);
  if (!response.ok && response.output.startsWith(INVALID_OPTION)) {
    throw new Error(`elegant-mermaid: ${response.output}`);
  }
  return operation.read(response);
}
