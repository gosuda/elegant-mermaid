import type { Diagnostic, RenderResult } from './types.js';

const MONO = 'var(--emd-font-mono, ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace)';
const ERROR = 'var(--emd-error, light-dark(#ca244d, #ff949d))';

const STYLE = `
:host { display: block; }
[part~="diagram"] { overflow-x: auto; }
svg { display: inline-block; max-width: 100%; height: auto; vertical-align: top; }
pre { margin: 0; font-family: ${MONO}; font-size: 0.875em; line-height: 1.43; white-space: pre; text-align: start; }
pre[part~="diagram"] { line-height: 1.2; }
[part~="problem"] {
  display: grid;
  gap: 8px;
  padding: 12px 16px;
  border: 1px solid var(--emd-border, light-dark(#8b8d98, #696e77));
  border-inline-start: 4px solid ${ERROR};
  border-radius: 8px;
  text-align: start;
  overflow-wrap: anywhere;
}
p, ol { margin: 0; }
ol { display: grid; gap: 12px; padding: 0; list-style: none; }
li { display: grid; gap: 4px; min-width: 0; }
code { font-family: ${MONO}; font-size: 0.875em; }
[part~="severity"] { font-weight: 600; }
[part~="excerpt"] { overflow-x: auto; }
mark {
  background: none;
  color: inherit;
  text-decoration: underline wavy ${ERROR};
  text-decoration-skip-ink: none;
  text-underline-offset: 4px;
}
`;

const SEVERITY = { error: 'Error', warning: 'Warning', info: 'Info' } as const;

/** What a block shows when it has no diagram: a summary and the diagnostics of its source. */
export interface Problem {
  readonly summary: string;
  readonly source: string;
  readonly diagnostics: readonly Diagnostic[];
}

let sheet: CSSStyleSheet | null = null;

function shadowOf(host: HTMLElement): ShadowRoot {
  if (host.shadowRoot !== null) {
    return host.shadowRoot;
  }
  const root = host.attachShadow({ mode: 'open' });
  if (sheet === null) {
    sheet = new CSSStyleSheet();
    sheet.replaceSync(STYLE);
  }
  root.adoptedStyleSheets = [sheet];
  return root;
}

function element<K extends keyof HTMLElementTagNameMap>(tag: K, part: string, text = ''): HTMLElementTagNameMap[K] {
  const node = document.createElement(tag);
  node.setAttribute('part', part);
  node.textContent = text;
  return node;
}

/** Maps a UTF-8 byte offset of a span to a UTF-16 index of the same text. */
function utf16Index(text: string, byteOffset: number): number {
  let bytes = 0;
  let index = 0;
  while (index < text.length && bytes < byteOffset) {
    const point = text.codePointAt(index) ?? 0;
    bytes += point < 0x80 ? 1 : point < 0x800 ? 2 : point < 0x10000 ? 3 : 4;
    index += point > 0xffff ? 2 : 1;
  }
  return index;
}

/** The source line of the diagnostic, with its span underlined; a span that ends the line marks one space. */
function excerpt(diagnostic: Diagnostic, source: string): HTMLPreElement {
  const start = utf16Index(source, diagnostic.span.start);
  const end = utf16Index(source, diagnostic.span.end);
  const lineStart = start === 0 ? 0 : source.lastIndexOf('\n', start - 1) + 1;
  const newline = source.indexOf('\n', start);
  const lineEnd = newline === -1 ? source.length : newline;
  const markEnd = Math.min(Math.max(end, start + 1), lineEnd);
  const mark = document.createElement('mark');
  mark.textContent = markEnd > start ? source.slice(start, markEnd) : ' ';
  const pre = element('pre', 'excerpt');
  pre.append(
    element('span', 'gutter', `${diagnostic.line} | `),
    source.slice(lineStart, start),
    mark,
    source.slice(markEnd, lineEnd),
  );
  return pre;
}

function item(diagnostic: Diagnostic, source: string): HTMLLIElement {
  const heading = element('p', 'heading');
  heading.append(
    element('strong', 'severity', SEVERITY[diagnostic.severity]),
    ' ',
    element('code', 'code', diagnostic.code),
    ` at line ${diagnostic.line}, column ${diagnostic.column}`,
  );
  const entry = element('li', 'diagnostic');
  entry.append(heading, element('p', 'message', diagnostic.message), excerpt(diagnostic, source));
  if (diagnostic.help !== '') {
    entry.append(element('p', 'help', `Help: ${diagnostic.help}`));
  }
  return entry;
}

export function showDiagram(host: HTMLElement, result: RenderResult): void {
  if (result.format === 'text') {
    shadowOf(host).replaceChildren(element('pre', 'diagram', result.text));
    return;
  }
  const figure = element('div', 'diagram');
  figure.innerHTML = result.svg;
  shadowOf(host).replaceChildren(figure);
}

export function showProblem(host: HTMLElement, problem: Problem): void {
  const summary = element('p', 'summary', problem.summary);
  summary.id = 'summary';
  const section = element('section', 'problem');
  section.setAttribute('aria-labelledby', 'summary');
  section.append(summary);
  if (problem.diagnostics.length > 0) {
    const list = element('ol', 'diagnostics');
    list.append(...problem.diagnostics.map((diagnostic) => item(diagnostic, problem.source)));
    section.append(list);
  }
  shadowOf(host).replaceChildren(section);
}
