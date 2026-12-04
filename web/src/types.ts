/** Diagnostic severity, as the `severity` field of `emd check --output-format json`. */
export type Severity = 'error' | 'warning' | 'info';

/** UTF-8 byte offsets into the source, with an exclusive `end`. */
export interface Span {
  readonly start: number;
  readonly end: number;
}

export interface Related {
  readonly span: Span;
  readonly line: number;
  readonly column: number;
  readonly message: string;
}

export interface Edit {
  readonly span: Span;
  readonly new_text: string;
}

export interface Fix {
  readonly title: string;
  readonly safety: 'safe' | 'unsafe';
  readonly edits: readonly Edit[];
}

/** One diagnostic in the schema v1 shape of `emd check --output-format json`. */
export interface Diagnostic {
  readonly code: string;
  readonly severity: Severity;
  readonly message: string;
  readonly span: Span;
  readonly line: number;
  readonly column: number;
  readonly end_line: number;
  readonly end_column: number;
  readonly related: readonly Related[];
  readonly help: string;
  readonly fixes: readonly Fix[];
}

/** Options of `emd render -e svg`. An absent option takes the CLI default. */
export interface SvgRenderOptions {
  readonly format?: 'svg' | undefined;
  /** The `-t` theme; `elegant-light` when absent. */
  readonly theme?: string | undefined;
  /** The `-b` background colour, such as `#ffffff`; the theme background when absent. */
  readonly background?: string | undefined;
  /** The `--width` limit in pixels; no limit when absent. */
  readonly maxWidth?: number | undefined;
}

/** Options of `emd render -e text --color never`. An absent option takes the CLI default. */
export interface TextRenderOptions {
  readonly format: 'text';
  /** The `-t` theme; `elegant-light` when absent. */
  readonly theme?: string | undefined;
  /** The `--charset` value; `unicode` when absent. */
  readonly charset?: 'unicode' | 'ascii' | undefined;
  /** The `--width` limit in columns; no limit when absent. */
  readonly maxWidth?: number | undefined;
}

export type RenderOptions = SvgRenderOptions | TextRenderOptions;

/** The `lint` object of an `emd.json` file. */
export interface LintConfig {
  readonly select?: readonly string[] | undefined;
  readonly ignore?: readonly string[] | undefined;
  readonly severity?: Readonly<Record<string, Severity | 'off'>> | undefined;
}

export interface FixOptions extends LintConfig {
  /** Also apply unsafe fixes, as `emd lint --fix --unsafe-fixes`. */
  readonly unsafe?: boolean | undefined;
}

export interface CheckResult {
  /** `false` when a diagnostic has severity `error`. */
  readonly ok: boolean;
  readonly diagnostics: readonly Diagnostic[];
}

export interface SvgResult extends CheckResult {
  readonly format: 'svg';
  /** The SVG document, byte for byte the stdout of the CLI; empty when `ok` is `false`. */
  readonly svg: string;
}

export interface TextResult extends CheckResult {
  readonly format: 'text';
  /** The text diagram, byte for byte the stdout of the CLI; empty when `ok` is `false`. */
  readonly text: string;
}

export type RenderResult = SvgResult | TextResult;

export interface FixResult {
  /** The source with the fixes applied. */
  readonly source: string;
  /** The number of fixes that were applied. */
  readonly applied: number;
  /** The lint diagnostics of the fixed source. */
  readonly diagnostics: readonly Diagnostic[];
}

export interface InitOptions {
  /** Run the engine in a Web Worker; `true` when absent. `false` runs it on the main thread. */
  readonly worker?: boolean | undefined;
  /** The URL of the folder that holds `worker.js`, `wasm/`, and `fonts/`; the folder of this module when absent. */
  readonly base?: string | URL | undefined;
}

/** An engine that runs in a Web Worker. */
export interface Engine {
  render(source: string, options?: SvgRenderOptions): Promise<SvgResult>;
  render(source: string, options: TextRenderOptions): Promise<TextResult>;
  render(source: string, options?: RenderOptions): Promise<RenderResult>;
  check(source: string): Promise<CheckResult>;
  lint(source: string, config?: LintConfig): Promise<CheckResult>;
  fix(source: string, options?: FixOptions): Promise<FixResult>;
  version(): Promise<string>;
}

/** An engine that runs on the main thread and answers synchronously. */
export interface SyncEngine {
  render(source: string, options?: SvgRenderOptions): SvgResult;
  render(source: string, options: TextRenderOptions): TextResult;
  render(source: string, options?: RenderOptions): RenderResult;
  check(source: string): CheckResult;
  lint(source: string, config?: LintConfig): CheckResult;
  fix(source: string, options?: FixOptions): FixResult;
  version(): string;
}
