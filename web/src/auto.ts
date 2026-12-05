import { init, render } from './index.js';
import { messageOf } from './protocol.js';
import type { Diagnostic, RenderOptions, RenderResult } from './types.js';
import { showDiagram, showProblem } from './view.js';

/** The blocks that mermaid.js renders, plus the Markdown code fence of most renderers. */
const SELECTOR = 'pre.mermaid, div.mermaid, code.language-mermaid';

const OPTION_ATTRIBUTES = [
  'data-emd-format',
  'data-emd-theme',
  'data-emd-light-theme',
  'data-emd-dark-theme',
  'data-emd-charset',
  'data-emd-background',
  'data-emd-max-width',
];

/** Elements that accept a shadow root; another block moves into a new `div`. */
const SHADOW_HOSTS = new Set([
  'article',
  'aside',
  'blockquote',
  'div',
  'footer',
  'h1',
  'h2',
  'h3',
  'h4',
  'h5',
  'h6',
  'header',
  'main',
  'nav',
  'p',
  'section',
  'span',
]);

const DARK = matchMedia('(prefers-color-scheme: dark)');
const MODULE_FOLDER = new URL('./', import.meta.url);

interface Block {
  /** The element that matched the selector; its text is the source. */
  readonly element: Element;
  /** The element that holds the block in the page: a `pre` around a matched `code`, else the element. */
  readonly outer: Element;
  readonly host: HTMLElement;
  key: string;
  busy: boolean;
  dirty: boolean;
}

type Outcome = { readonly result: RenderResult; readonly theme: string } | { readonly problem: string };

/** Details of the `emd-render` event that a block fires after each render. */
export interface RenderDetail {
  readonly ok: boolean;
  readonly diagnostics: readonly Diagnostic[];
}

const script =
  [...document.querySelectorAll<HTMLScriptElement>('script[src]')].find((tag) => tag.src === import.meta.url) ?? null;
const selector = script?.getAttribute('data-emd-selector') ?? SELECTOR;
/** The owner of each matched element, outer element, and host; only `claim` and `retire` change it. */
const blocks = new WeakMap<Node, Block>();
const live = new Set<Block>();
let ready: Promise<unknown> | null = null;

function installFonts(): void {
  for (const [weight, file] of [
    ['400', 'Inter-Regular.woff2'],
    ['600', 'Inter-SemiBold.woff2'],
  ] as const) {
    const url = new URL(`fonts/${file}`, MODULE_FOLDER).href;
    document.fonts.add(
      new FontFace('Inter', `url(${JSON.stringify(url)}) format('woff2')`, { weight, display: 'swap' }),
    );
  }
}

/** Loads the fonts and the engine when the page shows its first block. */
function prepare(): Promise<unknown> {
  if (ready === null) {
    if (script?.getAttribute('data-emd-fonts') !== 'false') {
      installFonts();
    }
    const worker = script?.getAttribute('data-emd-worker') ?? null;
    ready = worker === null ? init() : init({ worker: worker !== 'false' });
  }
  return ready;
}

function option(block: Block, name: string): string | null {
  return block.element.getAttribute(name) ?? block.outer.getAttribute(name) ?? script?.getAttribute(name) ?? null;
}

function themeOf(block: Block): string {
  const theme = option(block, 'data-emd-theme') ?? 'auto';
  if (theme !== 'auto') {
    return theme;
  }
  return DARK.matches
    ? (option(block, 'data-emd-dark-theme') ?? 'elegant-dark')
    : (option(block, 'data-emd-light-theme') ?? 'elegant-light');
}

/** The render options of the block, or the message that names a bad attribute. */
function optionsOf(block: Block): RenderOptions | string {
  const theme = themeOf(block);
  const width = option(block, 'data-emd-max-width');
  if (width !== null && !/^\d+$/.test(width)) {
    return `data-emd-max-width must be a whole number, not "${width}".`;
  }
  const maxWidth = width === null ? undefined : Number(width);
  const format = option(block, 'data-emd-format') ?? 'svg';
  if (format === 'text') {
    const charset = option(block, 'data-emd-charset') ?? 'unicode';
    if (charset !== 'unicode' && charset !== 'ascii') {
      return `data-emd-charset must be unicode or ascii, not "${charset}".`;
    }
    return { format, theme, charset, maxWidth };
  }
  if (format !== 'svg') {
    return `data-emd-format must be svg or text, not "${format}".`;
  }
  return { format, theme, background: option(block, 'data-emd-background') ?? undefined, maxWidth };
}

async function attempt(source: string, options: RenderOptions | string): Promise<Outcome> {
  if (typeof options === 'string') {
    return { problem: options };
  }
  try {
    await prepare();
  } catch (error) {
    return { problem: `elegant-mermaid could not load its WebAssembly engine: ${messageOf(error)}` };
  }
  try {
    return { result: await render(source, options), theme: options.theme ?? 'elegant-light' };
  } catch (error) {
    return { problem: `elegant-mermaid could not render this diagram: ${messageOf(error)}` };
  }
}

function summaryOf(result: RenderResult, theme: string): string {
  const errors = result.diagnostics.filter((diagnostic) => diagnostic.severity === 'error').length;
  if (errors > 0) {
    return `This diagram did not render: ${errors} ${errors === 1 ? 'error' : 'errors'}.`;
  }
  return `elegant-mermaid returned no output for this diagram. Check that the theme "${theme}" and the background colour are valid; a diagram above the layout limits also returns no output.`;
}

function present(block: Block, source: string, outcome: Outcome): void {
  const { host } = block;
  let detail: RenderDetail;
  if ('problem' in outcome) {
    showProblem(host, { summary: outcome.problem, source, diagnostics: [] });
    detail = { ok: false, diagnostics: [] };
  } else if (outcome.result.ok) {
    showDiagram(host, outcome.result);
    detail = { ok: true, diagnostics: outcome.result.diagnostics };
  } else {
    const { result } = outcome;
    showProblem(host, { summary: summaryOf(result, outcome.theme), source, diagnostics: result.diagnostics });
    detail = { ok: false, diagnostics: result.diagnostics };
  }
  host.setAttribute('data-emd-state', detail.ok ? 'rendered' : 'error');
  host.removeAttribute('aria-busy');
  host.dispatchEvent(new CustomEvent<RenderDetail>('emd-render', { bubbles: true, detail }));
}

async function refresh(block: Block): Promise<void> {
  if (blocks.get(block.host) !== block || !whole(block)) {
    return;
  }
  const source = block.element.textContent ?? '';
  const options = optionsOf(block);
  const key = JSON.stringify([source, options]);
  if (key === block.key) {
    return;
  }
  block.key = key;
  block.host.setAttribute('aria-busy', 'true');
  const outcome = await attempt(source, options);
  if (blocks.get(block.host) === block) {
    present(block, source, outcome);
  }
}

/** Renders the block, and once more after it if the block changed meanwhile. */
async function update(block: Block): Promise<void> {
  if (block.busy) {
    block.dirty = true;
    return;
  }
  block.busy = true;
  try {
    do {
      block.dirty = false;
      await refresh(block);
    } while (block.dirty);
  } finally {
    block.busy = false;
  }
}

/** Takes away a wrapper that the script made and leaves the page's nodes in it where the wrapper was. */
function unwrap(host: HTMLElement): void {
  host.replaceWith(...host.childNodes);
}

/** Puts the wrapper around `outer` alone; the page's nodes that it held stay where the wrapper was. */
function wrap(outer: Element, host: HTMLElement): void {
  unwrap(host);
  outer.replaceWith(host);
  host.replaceChildren(outer);
}

function hostOf(outer: Element): HTMLElement {
  if (outer instanceof HTMLElement && SHADOW_HOSTS.has(outer.localName) && outer.shadowRoot === null) {
    return outer;
  }
  const host = document.createElement('div');
  host.className = 'emd-diagram';
  wrap(outer, host);
  return host;
}

/** Whether the page took the block out of the `div` that wraps it. */
function outOfHost(block: Block): boolean {
  return !block.host.contains(block.outer);
}

/** Whether the host still holds the outer element and the outer element still holds the matched element. */
function whole(block: Block): boolean {
  return block.host.contains(block.outer) && block.outer.contains(block.element);
}

/**
 * The block that already owns the wrapper of `outer`: the block `outer` held before the page replaced its matched
 * element, or the block the page took out of the `div` that `outer` now sits in.
 */
function ownerOfOuter(outer: Element): Block | undefined {
  const held = blocks.get(outer);
  if (held?.outer === outer) {
    return held;
  }
  const parent = outer.parentElement;
  const wrapping = parent === null ? undefined : blocks.get(parent);
  return wrapping !== undefined && wrapping.host === parent && outOfHost(wrapping) ? wrapping : undefined;
}

/** Makes the block the owner of its matched element, its outer element, and its host. */
function claim(block: Block): void {
  for (const node of [block.element, block.outer, block.host]) {
    blocks.set(node, block);
  }
  live.add(block);
}

/**
 * Ends the block: it stops rendering and gives up every node it owns, so no lookup can return it and hand its wrapper
 * to a second block.
 */
function retire(block: Block): void {
  live.delete(block);
  for (const node of [block.element, block.outer, block.host]) {
    blocks.delete(node);
  }
}

/** Retires the block whose matched element left its outer element, and takes away its wrapper. */
function release(block: Block): void {
  retire(block);
  unwrap(block.host);
}

function adopt(element: Element): void {
  const known = blocks.get(element);
  if (known?.outer.contains(element)) {
    if (outOfHost(known)) {
      wrap(known.outer, known.host);
    }
    live.add(known);
    void update(known);
    return;
  }
  if (known !== undefined) {
    release(known);
  }
  if (element.parentElement?.closest(selector) != null) {
    return;
  }
  const parent = element.parentElement;
  const outer =
    element.localName === 'code' && parent?.localName === 'pre' && parent.children.length === 1 ? parent : element;
  const previous = ownerOfOuter(outer);
  if (previous !== undefined) {
    retire(previous);
  }
  const host = previous?.host ?? hostOf(outer);
  const block: Block = { element, outer, host, key: '', busy: false, dirty: false };
  if (outOfHost(block)) {
    wrap(outer, host);
  }
  claim(block);
  host.setAttribute('data-emd-state', 'pending');
  void update(block);
}

/** Renders every block in `root` that is not rendered yet; blocks added to the document later render by themselves. */
export function run(root: ParentNode = document): void {
  if (root instanceof Element && root.matches(selector)) {
    adopt(root);
  }
  for (const element of root.querySelectorAll(selector)) {
    adopt(element);
  }
}

/**
 * Keeps a block live only while its whole chain from host to matched element stays in the document. A block whose
 * matched element left it retires, a block taken out of its wrapper waits to return, and both lose the wrapper while
 * the page's nodes in it stay where it was. A block that left the document whole waits to return.
 */
function prune(): void {
  for (const block of live) {
    if (whole(block) && block.element.isConnected) {
      continue;
    }
    live.delete(block);
    if (!block.outer.contains(block.element)) {
      release(block);
    } else if (outOfHost(block)) {
      unwrap(block.host);
    }
  }
}

function refreshAll(): void {
  prune();
  for (const block of live) {
    void update(block);
  }
}

function ownerOf(node: Node): Block | undefined {
  for (let current: Node | null = node; current !== null; current = current.parentNode) {
    const block = blocks.get(current);
    if (block !== undefined) {
      return block;
    }
  }
  return undefined;
}

function changed(records: readonly MutationRecord[]): void {
  let removed = false;
  for (const record of records) {
    if (record.target === script) {
      refreshAll();
      continue;
    }
    removed ||= record.removedNodes.length > 0;
    const owner = live.size === 0 ? undefined : ownerOf(record.target);
    if (owner !== undefined) {
      void update(owner);
    }
    for (const node of record.addedNodes) {
      if (node instanceof Element) {
        run(node);
      }
    }
  }
  if (removed) {
    prune();
  }
}

function start(): void {
  run();
  new MutationObserver(changed).observe(document.documentElement, {
    childList: true,
    subtree: true,
    characterData: true,
    attributes: true,
    attributeFilter: OPTION_ATTRIBUTES,
  });
  DARK.addEventListener('change', refreshAll);
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', start, { once: true });
} else {
  start();
}
