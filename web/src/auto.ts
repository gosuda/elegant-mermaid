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

const DARK = matchMedia('(prefers-color-scheme: dark)');
const MODULE_FOLDER = new URL('./', import.meta.url);

interface Block {
  /** The element that matched the selector; its text is the source. */
  readonly element: HTMLElement;
  /** The element that holds the block in the page and that the script hides: a `pre` around a matched `code`, else the
   * element. */
  readonly outer: HTMLElement;
  /** The `div` right after the outer element that holds the shadow root with the output. */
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
/** The attributes that can change whether an element matches the selector. */
const MATCH_ATTRIBUTES = ['class', 'id', ...(selector.match(/(?<=\[\s*)[\w-]+/g) ?? [])];
/**
 * Whether the selector reads structure: a sibling combinator or a pseudo-class, such as `:last-child`, `:has()`, or
 * `:empty`. Without them a selector reads only an element's own attributes and its ancestors. A host, an empty sibling,
 * cannot change those, and the page changes them only through the attribute or the inserted subtree that a mutation
 * record names. With them, any change in the page and any host can change what matches, so each pass takes the hosts
 * out and searches every root that the script serves.
 */
const STRUCTURAL = /[+~:]/.test(selector);
/** Hides the element right in front of each host, so the script hides a block without changing it. */
const HIDE = new CSSStyleSheet();
HIDE.replaceSync(':has(+ div.emd-diagram[data-emd-state]) { display: none !important; }');
/** The block of each matched element and of its outer element; only `adopt` and `release` change it. */
const blocks = new WeakMap<Node, Block>();
/** Every host that the script made. */
const hosts = new WeakSet<Node>();
/** Every block that has not been released. */
const live = new Set<Block>();
/** The document and every shadow root that `run` was given, which a pass searches when the selector reads structure. */
const served = new Set<Document | ShadowRoot>();
const observer = new MutationObserver((records) => reconcile(records, [], []));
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
  block.element.dispatchEvent(new CustomEvent<RenderDetail>('emd-render', { bubbles: true, detail }));
}

async function refresh(block: Block): Promise<void> {
  if (!live.has(block)) {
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
  if (live.has(block)) {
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

/**
 * The element that holds a match in the page: the `pre` around a `code` that is its only element apart from the
 * script's hosts, else the match.
 */
function outerOf(element: HTMLElement): HTMLElement {
  const parent = element.parentElement;
  if (element.localName !== 'code' || parent?.localName !== 'pre') {
    return element;
  }
  for (const child of parent.children) {
    if (child !== element && !hosts.has(child)) {
      return element;
    }
  }
  return parent;
}

/** Whether the element is a page element in the document that matches the selector outside every other match. */
function standing(element: Element): element is HTMLElement {
  return (
    element instanceof HTMLElement &&
    !hosts.has(element) &&
    element.isConnected &&
    element.matches(selector) &&
    element.parentElement?.closest(selector) == null
  );
}

/** Whether the block still fits the page: its element stands and has the same outer element. */
function current(block: Block): boolean {
  return standing(block.element) && outerOf(block.element) === block.outer;
}

/** Makes a block of the match and hides its outer element; the pass puts the new host into the page at its end. */
function adopt(element: HTMLElement): void {
  const outer = outerOf(element);
  const root = outer.getRootNode();
  if ((root instanceof Document || root instanceof ShadowRoot) && !root.adoptedStyleSheets.includes(HIDE)) {
    root.adoptedStyleSheets.push(HIDE);
  }
  const host = document.createElement('div');
  host.className = 'emd-diagram';
  host.setAttribute('data-emd-state', 'pending');
  const block: Block = { element, outer, host, key: '', busy: false, dirty: false };
  blocks.set(element, block);
  blocks.set(outer, block);
  hosts.add(host);
  live.add(block);
  void update(block);
}

/** Ends the block, the only way a block ends: it stops rendering, gives up its elements, and removes its host. */
function release(block: Block): void {
  live.delete(block);
  blocks.delete(block.element);
  blocks.delete(block.outer);
  block.host.remove();
}

/** The block whose matched element or outer element holds the node. */
function ownerOf(node: Node): Block | undefined {
  for (let at: Node | null = node; at !== null; at = at.parentNode) {
    const block = blocks.get(at);
    if (block !== undefined) {
      return block;
    }
  }
  return undefined;
}

/** Adds the subtrees that page mutations ask a pass to search, and the blocks whose key they may change. */
function collect(records: Iterable<MutationRecord>, roots: Set<ParentNode>, touched: Set<Block>): void {
  for (const record of records) {
    if (record.target === script) {
      for (const block of live) {
        touched.add(block);
      }
      continue;
    }
    const owner = ownerOf(record.target);
    if (owner !== undefined) {
      touched.add(owner);
    }
    if (record.type === 'attributes' && record.target instanceof Element) {
      roots.add(record.target);
    }
    for (const node of record.addedNodes) {
      if (node instanceof Element) {
        roots.add(node);
      }
    }
  }
}

/**
 * Brings the blocks in line with the page as authored. When the selector reads structure, the pass takes every host
 * out of the page and searches every served root; otherwise it searches the subtrees that the mutations name. It
 * releases every block that no longer fits, adopts each standing match without a block among the searched elements and
 * the elements of released blocks, puts every host right after its outer element, drops the mutation records of its
 * own changes, and renders the touched blocks again if their source or options changed.
 */
function reconcile(
  records: readonly MutationRecord[],
  searched: Iterable<ParentNode>,
  rendered: Iterable<Block>,
): void {
  const changed = new Set(searched);
  const touched = new Set(rendered);
  collect(records, changed, touched);
  collect(observer.takeRecords(), changed, touched);
  const roots: Iterable<ParentNode> = STRUCTURAL ? served : changed;
  if (STRUCTURAL) {
    for (const block of live) {
      block.host.remove();
    }
  }
  const candidates: Element[] = [];
  for (const block of live) {
    if (!current(block)) {
      release(block);
      candidates.push(block.element);
    }
  }
  for (const root of roots) {
    if (root instanceof Element) {
      candidates.push(root);
    }
    for (const element of root.querySelectorAll(selector)) {
      candidates.push(element);
    }
  }
  for (const element of candidates) {
    if (!blocks.has(element) && standing(element)) {
      adopt(element);
    }
  }
  for (const block of live) {
    if (block.outer.nextElementSibling !== block.host) {
      block.outer.after(block.host);
    }
  }
  observer.takeRecords();
  for (const block of touched) {
    if (live.has(block)) {
      void update(block);
    }
  }
}

/** Renders every block in `root` that is not rendered yet; blocks added to the document later render by themselves. */
export function run(root: ParentNode = document): void {
  const tree = root instanceof Node ? root.getRootNode() : null;
  if (tree instanceof Document || tree instanceof ShadowRoot) {
    served.add(tree);
  }
  reconcile([], [root], []);
}

function start(): void {
  run();
  observer.observe(document.documentElement, {
    childList: true,
    subtree: true,
    characterData: true,
    attributes: true,
    attributeFilter: [...OPTION_ATTRIBUTES, ...MATCH_ATTRIBUTES],
  });
  DARK.addEventListener('change', () => reconcile([], [], live));
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', start, { once: true });
} else {
  start();
}
