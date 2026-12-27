import { expect, type Locator, type Page, type Route, test } from '@playwright/test';
import { encodeShare } from '../src/lib/share';

declare const process: { env: Record<string, string | undefined> };

const basePath = process.env.BASE_PATH ?? '';

const DEFAULT_FIRST_LINE = 'flowchart LR';
const SAMPLE_OUTPUT = 'Sample output while the engines load';
const EMPTY_MESSAGE = 'Empty diagram: add a Mermaid header such as flowchart TD; waiting for changes';
const IDENTICAL = 'Layout: identical · Text: identical · SVG: identical';
const BROKEN_SOURCE = 'flowchart LR\n A[x --> B';
const TREEMAP_SOURCE = [
  'treemap-beta',
  '  "Alpha"',
  '    "Sales": 0',
  '    "Support": 68.93',
  '  "Beta"',
  '    "Sales": 31.07',
].join('\n');
const RADAR_12_AXIS_LINES = [
  'radar-beta',
  '  axis A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12',
  '  curve C0 {5,5,5,5,5,5,5,5,5,5,5,5}',
  '  curve C1 {5,5,5,5,5,5,5,5,5,5,5,5}',
  '  curve C2 {5,5,5,5,5,5,5,5,5,5,5,5}',
  '  curve C3 {5,5,5,5,5,5,5,5,5,5,5,5}',
  '  curve C4 {5,5,5,5,5,5,5,5,5,5,5,5}',
  '  curve C5 {5,5,5,5,5,5,5,5,5,5,5,5}',
];
const RADAR_12_AXIS_SOURCE = RADAR_12_AXIS_LINES.join('\n');
const SPARSE_RADAR_SOURCE = 'radar-beta\n  axis A, B, C\n  curve Alpha {1,2,3}';
const NO_VISIBLE_TILE = 'No visible tile at this size.';
const GO_WASM = /\/wasm\/emd-go\.wasm(?:\?.*)?$/;
const RUST_WASM = /\/web\/wasm\/elegant_mermaid_wasm_bg\.wasm(?:\?.*)?$/;

type Engine = 'go' | 'rust';

function pane(page: Page, engine: Engine, tab = 'svg'): Locator {
  return page.locator(`#panel-${tab} [data-engine="${engine}"]`);
}

function comparison(page: Page): Locator {
  return page.getByTestId('comparison');
}

async function showPreviewIfNarrow(page: Page): Promise<void> {
  const previewBtn = page
    .getByRole('group', { name: 'Workspace view' })
    .getByRole('button', { name: 'Preview', exact: true });
  if (await previewBtn.isVisible()) {
    await previewBtn.click();
  }
}

async function showSourceIfNarrow(page: Page): Promise<void> {
  const sourceBtn = page
    .getByRole('group', { name: 'Workspace view' })
    .getByRole('button', { name: 'Source', exact: true });
  if (await sourceBtn.isVisible()) {
    await sourceBtn.click();
  }
}

async function openPlayground(page: Page): Promise<void> {
  await page.goto('./');
  await showPreviewIfNarrow(page);
  await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
  await page.getByRole('radio', { name: 'Compare' }).check();
  await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
  await expect(comparison(page)).toHaveText(IDENTICAL);
  await showSourceIfNarrow(page);
  await page.evaluate(() => {
    document.body.tabIndex = -1;
    document.body.focus();
    document.body.removeAttribute('tabindex');
  });
}

async function interceptWasm<T>(page: Page, url: RegExp, start: () => Promise<T>): Promise<Route> {
  const { promise, resolve } = Promise.withResolvers<Route>();
  await page.route(url, resolve, { times: 1 });
  await Promise.all([page.waitForRequest(url, { timeout: 5_000 }), start()]);
  return promise;
}

async function retryRustWithKeyboard(page: Page, tab: Locator): Promise<void> {
  await page.unroute(RUST_WASM);
  const retry = page.getByRole('button', { name: 'Retry Rust engine' });
  const download = await interceptWasm(page, RUST_WASM, () => retry.press('Enter'));
  try {
    await expect(tab).toBeFocused();
  } finally {
    await download.continue();
  }
}

async function setSource(page: Page, text: string): Promise<void> {
  await showSourceIfNarrow(page);
  await page.locator('.cm-content').click();
  await page.keyboard.press('ControlOrMeta+A');
  if (text === '') {
    await page.keyboard.press('Backspace');
  } else {
    await page.keyboard.insertText(text);
  }
}

async function svgText(page: Page, engine: Engine): Promise<string> {
  return pane(page, engine)
    .locator('img')
    .evaluate(async (image: HTMLImageElement) => (await fetch(image.src)).text());
}

function treemapDetails(page: Page, engine: Engine): Locator {
  return pane(page, engine).locator('details');
}

async function expectSalesMarker(preview: Locator): Promise<void> {
  const target = await preview.locator('img').evaluate(async (image: HTMLImageElement) => {
    const xml = new DOMParser().parseFromString(await (await fetch(image.src)).text(), 'image/svg+xml');
    const svg = xml.querySelector('svg');
    const label = Array.from(xml.querySelectorAll('text'))
      .find((text) => text.textContent === 'Sales')
      ?.querySelector('tspan');
    if (!svg || !label) throw new Error('Expected a visible Sales label');
    const x = label.x.baseVal.getItem(0).value;
    const y = label.y.baseVal.getItem(0).value;
    const tiles = Array.from(svg.querySelectorAll('rect'), (rect) => ({
      x: rect.x.baseVal.value,
      y: rect.y.baseVal.value,
      width: rect.width.baseVal.value,
      height: rect.height.baseVal.value,
    }));
    const tile = tiles
      .filter((r) => x >= r.x && x <= r.x + r.width && y >= r.y && y <= r.y + r.height)
      .sort((a, b) => a.width * a.height - b.width * b.height)[0];
    if (!tile) throw new Error('Expected a tile around Sales');
    const bounds = image.getBoundingClientRect();
    const sx = bounds.width / svg.viewBox.baseVal.width;
    const sy = bounds.height / svg.viewBox.baseVal.height;
    return { x: bounds.x + tile.x * sx, y: bounds.y + tile.y * sy, width: tile.width * sx, height: tile.height * sy };
  });
  const marker = await preview.locator('.marker').boundingBox();
  for (const key of ['x', 'y', 'width', 'height'] as const) expect(marker?.[key]).toBeCloseTo(target[key], 0);
}

async function setTreemap(page: Page): Promise<void> {
  await setSource(page, TREEMAP_SOURCE);
  await showPreviewIfNarrow(page);
  for (const engine of ['go', 'rust'] as const) {
    await expect(treemapDetails(page, engine).locator('summary')).toHaveText('Inspect 3 items');
  }
}

async function expectStatus(status: Locator, ...expected: string[]): Promise<void> {
  for (const text of expected) {
    await expect(status).toContainText(text);
  }
}

async function radarLegendOverlaps(page: Page, engine: Engine): Promise<boolean> {
  return pane(page, engine)
    .locator('img')
    .evaluate(async (image: HTMLImageElement) => {
      const xml = new DOMParser().parseFromString(await (await fetch(image.src)).text(), 'image/svg+xml');
      const sourceSvg = xml.querySelector('svg');
      if (sourceSvg === null) {
        throw new Error('Expected an SVG image');
      }
      const host = document.createElement('div');
      host.setAttribute('aria-hidden', 'true');
      host.style.position = 'fixed';
      host.style.left = '-10000px';
      host.style.top = '0';
      host.style.visibility = 'hidden';
      host.style.pointerEvents = 'none';
      document.body.append(host);
      try {
        const svg = document.importNode(sourceSvg, true) as SVGSVGElement;
        host.append(svg);
        const textByContent = (value: string) =>
          Array.from(svg.querySelectorAll('text')).find((text) => text.textContent?.trim() === value);
        const axis = textByContent('A3');
        const legend = textByContent('C4');
        if (axis === undefined || legend === undefined) {
          throw new Error('Expected A3 and C4 text in the radar SVG');
        }
        const axisBox = (axis as SVGGraphicsElement).getBBox();
        const legendBox = (legend as SVGGraphicsElement).getBBox();
        return (
          axisBox.x < legendBox.x + legendBox.width &&
          legendBox.x < axisBox.x + axisBox.width &&
          axisBox.y < legendBox.y + legendBox.height &&
          legendBox.y < axisBox.y + axisBox.height
        );
      } finally {
        host.remove();
      }
    });
}

test.describe('engines and output', () => {
  test('starts with Rust only and loads Go lazily when Compare is selected while preserving state', async ({
    page,
  }) => {
    const urls: string[] = [];
    page.on('request', (request) => urls.push(request.url()));
    await page.goto('./');
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await expect(pane(page, 'go')).toHaveCount(0);
    await expect(comparison(page)).toHaveCount(0);

    const rustOnlyImage = pane(page, 'rust').locator('img');
    await expect(rustOnlyImage).toBeVisible();
    await expect(rustOnlyImage).toHaveAttribute('alt', /^Mermaid flowchart diagram/);
    await expect(pane(page, 'rust').getByTestId('diagram-scale')).toHaveText(/^\d+ × \d+ px · \d+%$/);

    const initialEngineUrls = urls
      .map((url) => new URL(url))
      .filter((url) => /wasm_exec\.js$|\.wasm$|elegant_mermaid_wasm\.js$/.test(url.pathname));
    expect(new Set(initialEngineUrls.map((url) => url.pathname))).toEqual(
      new Set([`${basePath}/web/wasm/elegant_mermaid_wasm.js`, `${basePath}/web/wasm/elegant_mermaid_wasm_bg.wasm`]),
    );

    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
    await expect(comparison(page)).toHaveText(IDENTICAL);

    for (const engine of ['go', 'rust'] as const) {
      const image = pane(page, engine).locator('img');
      await expect(image).toBeVisible();
      const label = engine === 'go' ? 'Go' : 'Rust';
      await expect(image).toHaveAttribute('alt', new RegExp(`^${label}: Mermaid flowchart diagram`));
      expect(await image.getAttribute('src')).toMatch(/^blob:/);
      await expect(page.getByLabel(`${label} engine download`)).toHaveCount(0);
    }
    const engineUrls = urls
      .map((url) => new URL(url))
      .filter((url) => /wasm_exec\.js$|\.wasm$|elegant_mermaid_wasm\.js$/.test(url.pathname));
    expect(new Set(engineUrls.map((url) => url.pathname))).toEqual(
      new Set([
        `${basePath}/wasm/wasm_exec.js`,
        `${basePath}/wasm/emd-go.wasm`,
        `${basePath}/web/wasm/elegant_mermaid_wasm.js`,
        `${basePath}/web/wasm/elegant_mermaid_wasm_bg.wasm`,
      ]),
    );
    for (const url of engineUrls) {
      expect(url.searchParams.get('v') ?? '', `build version of ${url.pathname}`).not.toBe('');
    }
  });

  test('typing a diagram updates both panes and the comparison', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, 'flowchart LR\n A --> B');
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => svgText(page, engine)).toMatch(/>A</);
      await expect.poll(async () => svgText(page, engine)).toMatch(/>B</);
    }
    await expect(comparison(page)).toHaveText(IDENTICAL);
  });

  test('an invalid revision keeps the last valid output and marks it stale', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, BROKEN_SOURCE);
    await expect(page.locator('.cm-lint-marker')).toHaveCount(1);
    const diagnostic = page.getByRole('button', {
      name: /^Go and Rust error [a-z0-9-]+\/[a-z0-9-]+, line 2, column \d+: /,
    });
    await expect(diagnostic).toHaveCount(1);
    await expect(page.getByText('Showing the last valid revision')).toHaveCount(2);
    await expect(page.getByText(/^Revision \d+ \(stale\)$/)).toHaveCount(2);
    await expect(pane(page, 'go').locator('img')).toBeVisible();
    await expect(pane(page, 'rust').locator('img')).toBeVisible();
    await expect(comparison(page)).toHaveText('Comparison unavailable: current source has errors');
    await expect(page.getByText('Showing the last valid revision').first()).toHaveCSS('opacity', '1');
  });

  test('a diagnostic button selects its span in the editor', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, BROKEN_SOURCE);
    const diagnostic = page.getByRole('button', { name: /^Go and Rust error / });
    await diagnostic.focus();
    await page.keyboard.press('Enter');
    await expect(page.locator('.cm-content')).toBeFocused();
  });

  test('the Fix all safe issues control applies safe fixes with the Go engine', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, 'flowchart LR\n  A -> B\n');
    await expect(page.getByRole('button', { name: /^Go and Rust error / })).toBeVisible();
    await page.getByRole('button', { name: 'Fix all safe issues', exact: true }).click();
    await expect(page.locator('.cm-content')).toContainText('A --> B');
  });

  test('a running direct fix exposes Stop and stopping leaves the editor unchanged', async ({ page }) => {
    await page.route(/elegant_mermaid_wasm\.js(?:\?.*)?$/, async (route) => {
      const response = await route.fetch();
      const script = await response.text();
      const declaration = 'export function emdCall(';
      const body = `${script.replace(declaration, 'function nativeEmdCall(')}
export function emdCall(op, source, optionsJson) {
  if (op === 'fix') {
    for (;;) {}
  }
  return nativeEmdCall(op, source, optionsJson);
}`;
      await route.fulfill({ response, body });
    });

    await openPlayground(page);
    await page.getByRole('radio', { name: 'Rust' }).check();
    await setSource(page, 'flowchart LR\n  A -> B\n');
    await expect(page.getByRole('button', { name: /^Rust error / })).toBeVisible();
    await page.getByRole('button', { name: 'Fix all safe issues', exact: true }).click();

    const stop = pane(page, 'rust').getByRole('button', { name: 'Stop Rust engine' });
    await expect(stop).toBeVisible();
    await stop.click();
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'error');
    await expect(page.locator('.cm-content')).toContainText('A -> B');
    await expect(page.locator('.cm-content')).not.toContainText('A --> B');
  });

  test('an empty editor shows the empty message and the empty-source diagnostic', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, '');
    await expect(page.getByText(EMPTY_MESSAGE)).toHaveCount(2);
    await expect(
      page.getByRole('button', {
        name: 'Go and Rust error common/empty-source, line 1, column 1: source is empty',
      }),
    ).toBeVisible();
    await expect(comparison(page)).toHaveText('Comparison unavailable: current source has errors');
    await expect(page.getByLabel('Playground status')).not.toContainText(/render pending/i);
  });

  test('a failing engine does not block switching to the other and can be retried', async ({ page }) => {
    await page.route(RUST_WASM, (route) => route.abort());
    await page.goto('./');
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'error');
    await expect(pane(page, 'rust')).toContainText('The Rust engine could not load:');
    await expect(pane(page, 'rust')).toContainText('Check your connection, then select Retry Rust engine.');
    await expect(page.getByRole('radio', { name: 'Rust' })).toBeDisabled();
    await expect(page.getByRole('radio', { name: 'Compare' })).toBeDisabled();
    await expect(page.getByRole('radio', { name: 'Go', exact: true })).toBeEnabled();
    const tab = page.getByRole('tab', { name: 'SVG', selected: true });
    await retryRustWithKeyboard(page, tab);
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await expect(tab).toBeFocused();
    await expect(page.getByRole('radio', { name: 'Compare' })).toBeEnabled();
    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
    await expect(comparison(page)).toHaveText(IDENTICAL);
  });

  test('a failed engine remains recoverable after selecting the healthy engine', async ({ page }) => {
    await page.route(RUST_WASM, (route) => route.abort());
    await page.goto('./');
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'error');
    await page.getByRole('radio', { name: 'Go', exact: true }).check();
    await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
    await expect(pane(page, 'rust')).toHaveCount(0);
    await page.getByRole('tab', { name: 'Text' }).press('Enter');
    const tab = page.getByRole('tab', { name: 'Text', selected: true });
    await retryRustWithKeyboard(page, tab);
    const status = page.getByRole('contentinfo', { name: 'Playground status' });
    await expect(status.getByText(/^Rust\s+ready$/i)).toBeVisible();
    await expect(tab).toBeFocused();
    await expect(page.getByRole('radio', { name: 'Compare' })).toBeEnabled();
    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(comparison(page)).toHaveText(IDENTICAL);
  });

  test('renders when Promise.withResolvers is absent in both realms', async ({ page }) => {
    await page.addInitScript(() => {
      Object.defineProperty(Promise, 'withResolvers', { configurable: true, value: undefined });
    });
    let workerRequests = 0;
    await page.route(/engine(?:[.-])worker.*\.js(?:\?.*)?$/, async (route) => {
      workerRequests += 1;
      const response = await route.fetch();
      const prefix = [
        "Object.defineProperty(Promise, 'withResolvers', { configurable: true, value: undefined });",
        "Object.defineProperty(globalThis, 'emdCall', { configurable: true, set(value) {",
        "  setTimeout(() => Object.defineProperty(globalThis, 'emdCall', { configurable: true, writable: true, value }), 25);",
        '} });',
      ].join('\n');
      await route.fulfill({
        response,
        body: `${prefix}\n${await response.text()}`,
      });
    });
    await openPlayground(page);
    expect(workerRequests).toBe(2);
  });

  test('a stalled download shows a native progress element named for its engine', async ({ page }) => {
    await page.route(RUST_WASM, async (route) => {
      const { promise, resolve } = Promise.withResolvers<void>();
      setTimeout(resolve, 2500);
      await promise;
      await route.continue();
    });
    await page.goto('./');
    await expect(page.getByRole('progressbar', { name: 'Rust engine download' })).toBeVisible();
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
  });
});

test.describe('preview recovery', () => {
  test('invalid source on the first shared visit cannot show the default diagram', async ({ page }) => {
    const encoded = await encodeShare({
      src: BROKEN_SOURCE,
      opt: { theme: 'elegant-light', background: null, charset: 'unicode', max_width: null },
    });
    await page.goto(`./#s=${encoded}`);
    await expect(page.getByRole('button', { name: /^Rust error / })).toBeVisible();
    await expect(page.getByLabel(SAMPLE_OUTPUT)).toBeHidden();
    await expect(page.getByRole('tabpanel').getByRole('img')).toHaveCount(0);
  });

  test('two failed downloads leave neither a sample nor a pending render', async ({ page }) => {
    await page.route(GO_WASM, (route) => route.abort());
    await page.route(RUST_WASM, (route) => route.abort());
    await page.goto('./');
    await expect(page.getByRole('button', { name: 'Retry Rust engine' })).toBeVisible();
    await page.getByRole('radio', { name: 'Go', exact: true }).check();
    for (const name of ['Go', 'Rust']) {
      await expect(page.getByRole('button', { name: `Retry ${name} engine` })).toBeVisible();
    }
    await expect.soft(page.getByLabel(SAMPLE_OUTPUT)).toBeHidden();
    await expect(page.getByLabel('Playground status')).not.toContainText(/render pending/i);
  });

  for (const [outcome, action] of [
    ['succeeds', 'continue'],
    ['fails', 'abort'],
  ] as const) {
    test(`the live status keeps Rust retry guidance when Go ${outcome} later`, async ({ page }) => {
      await page.route(RUST_WASM, (route) => route.abort());
      await page.goto('./', { waitUntil: 'domcontentloaded' });
      const status = page.getByRole('status');
      await expect(page.getByRole('button', { name: 'Retry Rust engine' })).toBeVisible();
      await expectStatus(status, 'Rust', 'Retry');
      const go = await interceptWasm(page, GO_WASM, () => page.getByRole('radio', { name: 'Go', exact: true }).check());
      try {
        await expectStatus(status, 'Rust', 'Retry');
      } finally {
        await go[action]();
      }
      if (outcome === 'fails') {
        await expect(page.getByRole('button', { name: 'Retry Go engine' })).toBeVisible();
        await expectStatus(status, 'Go', 'Rust', 'Retry');
      } else {
        await expect(pane(page, 'go').locator('img')).toBeVisible();
        await expectStatus(status, 'Rust', 'Retry');
      }
    });
  }

  test('a new source leaves no render pending for the unselected engine', async ({ page }) => {
    await openPlayground(page);
    await page.getByRole('tab', { name: 'Text' }).click();
    for (const engine of ['Go', 'Rust']) {
      await page.getByRole('radio', { name: engine, exact: true }).check();
      await setSource(page, `flowchart LR\n  ${engine}Only --> Done`);
      await expect(page.getByRole('tabpanel')).toContainText(`${engine}Only`);
      await expect(page.getByLabel('Playground status')).not.toContainText(/render pending/i);
    }
  });

  test('the empty-source diagnostic suggests a header that renders without a direction warning', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, '');
    const problems = page.getByRole('region', { name: 'Problems' });
    const help = problems.getByRole('list').getByText(/\bflowchart\b/i);
    await expect(help).toBeVisible();
    const header = ((await help.textContent()) ?? '').match(/\bflowchart\b(?:\s+\w+)?/i)?.[0];
    expect(header).toBeDefined();
    await setSource(page, `${header}\n  First --> Second`);
    await expect(comparison(page)).toHaveText(IDENTICAL);
    await expect(problems.locator('[aria-busy="true"]')).toHaveCount(0);
    await expect(problems.getByRole('alert')).toHaveCount(0);
    await expect(problems.getByRole('button', { name: /\bwarning\b/i })).toHaveCount(0);
  });
});

test.describe('enlarged SVG', () => {
  for (const [engine, name, width] of [
    ['go', 'Go', 1280],
    ['rust', 'Rust', 320],
  ] as const) {
    test(`${name} fits and zooms the current diagram without scrolling the page at ${width} px`, async ({ page }) => {
      await page.setViewportSize({ width, height: 800 });
      await openPlayground(page);
      const words = 'Oak Ash Elm Pine Fir Cedar Birch Lime Maple Hazel Alder Beech Holly Palm Spruce Willow'.split(' ');
      const edges = words.slice(1).map((word, i) => `  ${words[i]} --> ${word}`);
      await setSource(page, ['flowchart LR', ...edges].join('\n'));
      await showPreviewIfNarrow(page);
      await expect.poll(() => svgText(page, engine)).toContain('Willow');

      const preview = pane(page, engine)
        .getByRole('group', { name: `${name} SVG output` })
        .locator('img');
      const original = await preview.evaluate(async (img: HTMLImageElement) => {
        await img.decode();
        const xml = new DOMParser().parseFromString(await (await fetch(img.src)).text(), 'image/svg+xml');
        const svg = xml.querySelector('svg');
        if (!svg) throw new Error('Expected an SVG document');
        const { width, height } = svg.viewBox.baseVal;
        return { src: img.src, width, height, shown: img.width };
      });
      expect(original.width).toBeGreaterThan(width);
      expect(original.shown).toBeLessThan(original.width);
      const opener = pane(page, engine).getByRole('button', { name: `Enlarge ${name} diagram`, exact: true });
      await expect(opener).toHaveText('Enlarge');
      await opener.press('Enter');
      const dialog = page.getByRole('dialog', { name: `${name} diagram`, exact: true });
      await expect(dialog).toBeVisible();
      expect(await dialog.evaluate((el) => el.matches(':modal') && el.contains(document.activeElement))).toBe(true);
      const image = dialog.locator('img');
      const region = dialog.getByRole('region', { name: `${name} diagram canvas` });
      const pressed = dialog.getByRole('button', { pressed: true });
      const expectScale = async (factor: number) => {
        await expect(pressed).toHaveAccessibleName(`${100 * factor}%`);
        await expect(image).toHaveAttribute('src', original.src);
        const bounds = await image.boundingBox();
        expect(bounds?.width).toBeCloseTo(original.width * factor, 1);
        expect(bounds?.height).toBeCloseTo(original.height * factor, 1);
      };
      await expectScale(1);
      await region.focus();
      await expect(region).toBeFocused();
      const left = await region.evaluate((el) => el.scrollLeft);
      await page.keyboard.press('ArrowRight');
      await expect.poll(() => region.evaluate((el) => el.scrollLeft)).toBeGreaterThan(left);

      await dialog.getByRole('button', { name: 'Fit', exact: true }).press('Space');
      await expect(pressed).toHaveAccessibleName('Fit');
      await expect(image).toBeInViewport({ ratio: 1 });
      const fits = await region.evaluate(
        (el) => el.scrollWidth <= el.clientWidth && el.scrollHeight <= el.clientHeight,
      );
      expect(fits).toBe(true);
      await dialog.getByRole('button', { name: '200%', exact: true }).click();
      await expectScale(2);
      expect(await region.evaluate((el) => el.scrollWidth)).toBe(Math.round(2 * original.width));
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(width);
      await page.keyboard.press('Escape');
      await expect(opener).toBeFocused();
      await expect(page.locator('dialog img')).toHaveCount(0);

      await opener.click();
      await expectScale(1);
      await dialog.getByRole('button', { name: 'Close', exact: true }).click();
      await expect(opener).toBeFocused();
      await expect(page.locator('dialog img')).toHaveCount(0);
      await expect(preview).toHaveAttribute('src', original.src);
      expect(await preview.evaluate((img: HTMLImageElement) => img.width)).toBe(original.shown);
      expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(width);
    });
  }

  test('200% doubles the painted diagram, not just the image box', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, 'flowchart LR\n  Sketch --> Verify');
    await expect.poll(() => svgText(page, 'go')).toContain('Sketch');
    await page.getByRole('button', { name: 'Enlarge Go diagram' }).click();
    const dialog = page.getByRole('dialog', { name: 'Go diagram' });
    const image = dialog.locator('img');
    const paintedRows = async () => {
      await expect(image).toBeInViewport({ ratio: 1 });
      const png = await image.screenshot({ scale: 'css' });
      return page.evaluate(async (bytes) => {
        const bitmap = await createImageBitmap(new Blob([new Uint8Array(bytes)]));
        const { width, height } = bitmap;
        const context = new OffscreenCanvas(width, height).getContext('2d');
        if (!context) throw new Error('Cannot read diagram pixels');
        context.drawImage(bitmap, 0, 0);
        const pixels = new Uint32Array(context.getImageData(0, 0, width, height).data.buffer);
        const backgroundAndLetterbox = 2;
        let rows = 0;
        for (let i = 0; i < pixels.length; i += width) {
          const colors = new Set(pixels.subarray(i + 1, i + width - 1));
          if (colors.size > backgroundAndLetterbox) rows++;
        }
        return rows;
      }, Array.from<number>(png));
    };
    const native = await paintedRows();
    expect(native).toBeGreaterThan(0);
    await dialog.getByRole('button', { name: '200%' }).click();
    expect(Math.abs((await paintedRows()) - 2 * native)).toBeLessThanOrEqual(4);
    await dialog.getByRole('button', { name: '100%' }).click();
    expect(await paintedRows()).toBe(native);
  });

  test('does not offer the previous SVG while a source or option edit waits to render', async ({ page }) => {
    const start = Date.now();
    await page.clock.install({ time: start });
    await openPlayground(page);
    const actions = page.getByRole('button', { name: /^Enlarge (Go|Rust) diagram$/ });
    await expect(actions).toHaveCount(2);
    const theme = page.getByRole('combobox', { name: 'Theme', exact: true });
    const original = await theme.inputValue();
    await theme.focus();
    await page.clock.pauseAt(start + 120_000);
    await theme.selectOption('nord');
    await expect(actions).toHaveCount(0);
    await theme.selectOption(original);
    await expect(actions).toHaveCount(2);
    await page.locator('.cm-content').focus();
    await page.keyboard.press('ControlOrMeta+A');
    await page.keyboard.press('Backspace');
    await expect(page.locator('.cm-content')).toHaveText('');
    await expect(actions).toHaveCount(0);
  });

  test('the selected zoom has a distinct keyboard focus indicator in forced colors', async ({ page }) => {
    await page.emulateMedia({ forcedColors: 'active' });
    await openPlayground(page);
    await page.getByRole('button', { name: 'Enlarge Go diagram' }).press('Enter');
    const dialog = page.getByRole('dialog', { name: 'Go diagram' });
    const selected = dialog.getByRole('button', { pressed: true });
    const outline = () =>
      selected.evaluate((button) => {
        const style = getComputedStyle(button);
        return [style.outline, style.outlineOffset];
      });
    await dialog.getByRole('button', { name: 'Fit', exact: true }).focus();
    const resting = await outline();
    await page.keyboard.press('Tab');
    await expect(selected).toBeFocused();
    expect(await outline()).not.toEqual(resting);
    await expect(selected).not.toHaveCSS('outline-style', 'none');
  });

  test('a new link keeps keyboard focus in the output when Enlarge has focus', async ({ page }) => {
    await openPlayground(page);
    const opener = page.getByRole('button', { name: 'Enlarge Go diagram' });
    const source = await encodeShare({
      src: 'flowchart TD\n  Changed --> Diagram',
      opt: { theme: 'elegant-light', background: null, charset: 'unicode', max_width: null },
    });
    await opener.focus();
    await page.goto(`./#s=${source}`);
    await expect.poll(() => svgText(page, 'go')).toContain('Changed');
    await expect(opener).toBeVisible();
    await expect(page.getByRole('tab', { name: 'SVG' })).toBeFocused();
  });

  test('a new revision closes the dialog and only current SVGs can reopen it', async ({ page }) => {
    await openPlayground(page);
    const actions = page.getByRole('button', { name: /^Enlarge (Go|Rust) diagram$/ });
    await expect(actions).toHaveCount(2);
    await page.getByRole('tab', { name: 'Text' }).click();
    await expect(actions).toHaveCount(0);
    await page.getByRole('tab', { name: 'SVG' }).click();
    await page.getByRole('button', { name: 'Enlarge Go diagram' }).click();
    await expect(page.getByRole('dialog', { name: 'Go diagram' })).toBeVisible();
    await page.keyboard.press('Tab');
    await expect(page.getByRole('dialog', { name: 'Go diagram' })).toBeVisible();
    const invalid = await encodeShare({
      src: BROKEN_SOURCE,
      opt: { theme: 'elegant-light', background: null, charset: 'unicode', max_width: null },
    });
    await page.goto(`./#s=${invalid}`);
    await expect(page.getByText('Showing the last valid revision')).toHaveCount(2);
    await expect(page.getByRole('dialog')).toHaveCount(0);
    await expect(page.getByRole('tab', { name: 'SVG' })).toBeFocused();
    await expect(page.locator('dialog img')).toHaveCount(0);
    await expect(actions).toHaveCount(0);
    await setSource(page, '');
    await expect(page.getByText(EMPTY_MESSAGE)).toHaveCount(2);
    await expect(actions).toHaveCount(0);
  });
});

test.describe('treemap inspector', () => {
  test('both engines distinguish duplicate Sales leaves and recover searches', async ({ page }) => {
    await openPlayground(page);
    await setTreemap(page);
    for (const engine of ['go', 'rust'] as const) {
      const details = treemapDetails(page, engine);
      const summary = details.locator('summary');
      await summary.click();
      const search = details.getByLabel('Find an item');
      const status = details.getByRole('status');
      const previous = details.getByRole('button', { name: 'Previous' });
      const next = details.getByRole('button', { name: 'Next' });
      await expect(search).toBeVisible();
      await expect(search).toHaveValue('');
      await expectStatus(status, 'Sales', 'Alpha', '0', '3', NO_VISIBLE_TILE);

      await search.fill('sales');
      await expectStatus(status, 'Sales', 'Alpha', '0', '2', NO_VISIBLE_TILE);

      await next.click();
      await expectStatus(status, 'Sales', 'Beta', '31.07', '2');
      await expectSalesMarker(pane(page, engine));
      await expect(status).not.toContainText(NO_VISIBLE_TILE);

      await next.click();
      await expectStatus(status, 'Alpha', '0', NO_VISIBLE_TILE);
      await expect(pane(page, engine).locator('.marker')).toHaveCount(0);

      await previous.click();
      await expectStatus(status, 'Beta', '31.07');
      await expect(status).not.toContainText(NO_VISIBLE_TILE);

      await search.fill('support');
      await expectStatus(status, 'Support', 'Alpha', '68.93');
      await expect(status).not.toContainText(NO_VISIBLE_TILE);

      await search.fill('Alpha');
      await expect(status).toHaveText(/^No matching items for .*Alpha/);
      const clear = details.getByRole('button', { name: 'Clear search' });
      await expect(clear).toBeVisible();
      await clear.click();
      await expect(search).toHaveValue('');
      await expect(status).not.toContainText('No matching items');
      await expect(status).toContainText(/Sales|Support/);

      await search.fill('sales');
      await expectStatus(status, 'Sales', 'Alpha', NO_VISIBLE_TILE);
    }
  });

  test('non-treemap and error revisions remove an open inspector', async ({ page }) => {
    await openPlayground(page);
    await setTreemap(page);
    for (const engine of ['go', 'rust'] as const) {
      const details = treemapDetails(page, engine);
      await details.locator('summary').click();
      await expect(details.getByLabel('Find an item')).toBeVisible();
    }

    await setSource(page, 'flowchart LR\n A --> B');
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => svgText(page, engine)).toMatch(/>A</);
      await expect.poll(async () => svgText(page, engine)).toMatch(/>B</);
    }
    await expect(comparison(page)).toHaveText(IDENTICAL);
    for (const engine of ['go', 'rust'] as const) {
      await expect(treemapDetails(page, engine).locator('summary')).toHaveCount(0);
    }

    await setTreemap(page);
    for (const engine of ['go', 'rust'] as const) {
      await treemapDetails(page, engine).locator('summary').click();
    }
    await setSource(page, BROKEN_SOURCE);
    await expect(page.locator('.cm-lint-marker')).toHaveCount(1);
    await expect(page.getByText('Showing the last valid revision')).toHaveCount(2);
    for (const engine of ['go', 'rust'] as const) {
      await expect(treemapDetails(page, engine).locator('summary')).toHaveCount(0);
    }
  });

  test('the inspector has no horizontal overflow at 320 px', async ({ page }) => {
    await page.setViewportSize({ width: 320, height: 800 });
    await openPlayground(page);
    await setTreemap(page);
    for (const engine of ['go', 'rust'] as const) {
      const details = treemapDetails(page, engine);
      await details.locator('summary').click();
      await details.getByLabel('Find an item').fill('sales');
      await expect(details.getByRole('status')).toContainText(NO_VISIBLE_TILE);
    }
    const overflow = await page.evaluate(
      () => document.documentElement.scrollWidth - document.documentElement.clientWidth,
    );
    expect(overflow).toBeLessThanOrEqual(0);
  });
});

test.describe('radar legend action', () => {
  const makeRoom = (page: Page): Locator => page.getByRole('button', { name: 'Make room for legend', exact: true });

  test('offers one make-room action for a crowded radar on the SVG tab and undo restores it', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, RADAR_12_AXIS_SOURCE);
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => svgText(page, engine)).toContain('>A3<');
      await expect.poll(async () => svgText(page, engine)).toContain('>C4<');
      await expect.poll(async () => radarLegendOverlaps(page, engine)).toBe(true);
    }
    await expect(makeRoom(page)).toHaveCount(1);
    await expect(makeRoom(page)).toBeVisible();

    await page.getByRole('tab', { name: 'Text' }).click();
    await expect(makeRoom(page)).toHaveCount(0);
    await page.getByRole('tab', { name: 'SVG' }).click();
    await expect(makeRoom(page)).toHaveCount(1);
    await expect(makeRoom(page)).toBeVisible();

    await makeRoom(page).click();
    await expect(page.locator('.cm-content')).toContainText(/%%\{init:.*"marginRight":\s*\d+/);
    const linesAfterFix = await page
      .locator('.cm-line')
      .evaluateAll((elements) => elements.map((element) => element.textContent ?? ''));
    while (linesAfterFix.length > 0 && linesAfterFix[linesAfterFix.length - 1] === '') {
      linesAfterFix.pop();
    }
    expect(linesAfterFix.filter((line) => !/%%\{init:.*"marginRight":\s*\d+/.test(line))).toEqual(RADAR_12_AXIS_LINES);
    expect(linesAfterFix.some((line) => /%%\{init:.*"marginRight":\s*\d+/.test(line))).toBe(true);
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => radarLegendOverlaps(page, engine)).toBe(false);
    }
    await expect(makeRoom(page)).toHaveCount(0);

    await page.locator('.cm-content').click();
    await page.keyboard.press('ControlOrMeta+Z');
    await expect
      .poll(async () => {
        const lines = await page
          .locator('.cm-line')
          .evaluateAll((elements) => elements.map((element) => element.textContent ?? ''));
        while (lines.length > 0 && lines[lines.length - 1] === '') {
          lines.pop();
        }
        return lines;
      })
      .toEqual(RADAR_12_AXIS_LINES);
    await expect(makeRoom(page)).toHaveCount(1);
    await expect(makeRoom(page)).toBeVisible();
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => radarLegendOverlaps(page, engine)).toBe(true);
    }
  });

  test('keeps typing after a hand-drawn legend edit in a separate undo step', async ({ page }) => {
    await openPlayground(page);
    const source = `%%{init: {"look":"handDrawn"}}%%\n${RADAR_12_AXIS_SOURCE}`;
    await setSource(page, source);
    await makeRoom(page).focus();
    await page.clock.setFixedTime(Date.now());
    await page.keyboard.press('Enter');
    const editor = page.locator('.cm-content');
    const contents = async () => (await editor.locator('.cm-line').allTextContents()).join('\n');
    await expect(editor).toContainText('marginRight');
    await expect(editor).toBeFocused();
    const edited = await contents();
    await page.keyboard.press('Space');
    expect(await contents()).not.toBe(edited);
    await page.keyboard.press('ControlOrMeta+Z');
    expect(await contents()).toBe(edited);
    await page.keyboard.press('ControlOrMeta+Z');
    await expect(makeRoom(page)).toBeVisible();
    expect(await contents()).toBe(source);
  });

  test('offers the edit for unnamed markers but not for the same chart with its legend hidden', async ({ page }) => {
    const source = [
      '---',
      'config:',
      '  radar:',
      '    width: 80',
      '    height: 80',
      '    marginRight: 39',
      '---',
      'radar-beta',
      '  axis A, B, C, D',
      ...Array.from({ length: 4 }, (_, i) => `  curve c${i}[""] {1, 2, 3, 4}`),
    ].join('\n');
    await openPlayground(page);
    await setSource(page, source);
    await expect(makeRoom(page)).toBeVisible();
    await setSource(page, `${source}\n  showLegend false`);
    await expect.poll(() => svgText(page, 'go')).not.toContain("<rect class='emd-s-series-");
    await expect(comparison(page)).toHaveText(IDENTICAL);
    await expect(makeRoom(page)).toHaveCount(0);
  });

  test('shows no make-room action for sparse, legend-free, or stale radar output', async ({ page }) => {
    await openPlayground(page);

    await setSource(page, SPARSE_RADAR_SOURCE);
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => svgText(page, engine)).toContain('Alpha');
    }
    await expect(comparison(page)).toHaveText(IDENTICAL);
    await expect(makeRoom(page)).toHaveCount(0);

    await setSource(page, `${RADAR_12_AXIS_SOURCE}\n  showLegend false`);
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => svgText(page, engine)).toContain('>A3<');
      await expect.poll(async () => svgText(page, engine)).not.toContain('>C4<');
    }
    await expect(comparison(page)).toHaveText(IDENTICAL);
    await expect(makeRoom(page)).toHaveCount(0);

    await setSource(page, RADAR_12_AXIS_SOURCE);
    for (const engine of ['go', 'rust'] as const) {
      await expect.poll(async () => svgText(page, engine)).toContain('>A3<');
      await expect.poll(async () => svgText(page, engine)).toContain('>C4<');
      await expect.poll(async () => radarLegendOverlaps(page, engine)).toBe(true);
    }
    await expect(makeRoom(page)).toHaveCount(1);
    await expect(makeRoom(page)).toBeVisible();

    await setSource(page, BROKEN_SOURCE);
    await expect(page.locator('.cm-lint-marker')).toHaveCount(1);
    await expect(page.getByText('Showing the last valid revision')).toHaveCount(2);
    for (const engine of ['go', 'rust'] as const) {
      await expect(pane(page, engine).locator('img')).toBeVisible();
    }
    await expect(comparison(page)).toHaveText('Comparison unavailable: current source has errors');
    await expect(makeRoom(page)).toHaveCount(0);
  });
});

test.describe('themes and document precedence', () => {
  test('exposes From document, built-in themes, and upstream themes and surfaces active overrides', async ({
    page,
  }) => {
    await openPlayground(page);
    await setSource(page, '---\nconfig:\n  theme: dark\n---\nflowchart LR\n  A --> B\n');
    await expect(page.getByTestId('theme-source')).toHaveText('Overrides document (dark)');

    const themeSelect = page.getByLabel('Theme');
    await themeSelect.selectOption('');
    await expect(page.getByTestId('theme-source')).toHaveText('Document: dark');
    await expect.poll(() => svgText(page, 'rust')).toContain('.emd-bg{fill:#333333}');
    await expect(comparison(page)).toHaveText(IDENTICAL);

    for (const candidate of ['neutral-light', 'neutral-dark', 'glimmer', 'forest']) {
      await themeSelect.selectOption(candidate);
      await expect(comparison(page)).toHaveText(IDENTICAL);
    }
  });
});

test.describe('share links', () => {
  test('copies a link that restores source and options', async ({ page, context }) => {
    await context.grantPermissions(['clipboard-read', 'clipboard-write']);
    await openPlayground(page);
    await setSource(page, 'flowchart TB\n  X --> Y\n');
    await page.getByLabel('Theme').selectOption('nord');
    await expect(page.getByLabel('Charset')).toHaveCount(0);
    await page.getByRole('tab', { name: 'Text' }).click();
    await page.getByLabel('Charset').selectOption('ascii');
    await page.getByRole('tab', { name: 'SVG' }).click();
    await expect(page.getByLabel('Charset')).toHaveCount(0);
    await page.getByRole('tab', { name: 'Text' }).click();
    await expect(page.getByLabel('Charset')).toHaveValue('ascii');
    await page.getByRole('button', { name: 'Copy link' }).click();
    await expect(page.getByRole('status')).toContainText('Link copied');
    const link = await page.evaluate(() => navigator.clipboard.readText());
    const url = new URL(link);
    expect(url.hash.startsWith('#s=')).toBe(true);
    expect(url.pathname).toBe(new URL(page.url()).pathname);
    expect(url.hash).not.toMatch(/[=+/]$/);

    const second = await context.newPage();
    const seen: string[] = [];
    second.on('request', (request) => seen.push(request.url()));
    await second.goto(link);
    await expect(second.locator('.cm-content')).toContainText('X --> Y');
    await expect(second.getByLabel('Theme')).toHaveValue('nord');
    await second.getByRole('tab', { name: 'Text' }).click();
    await expect(second.getByLabel('Charset')).toHaveValue('ascii');
    if (basePath !== '') {
      expect(seen.filter((entry) => new URL(entry).pathname === '/')).toEqual([]);
    }
  });

  test('loads links changed in the same tab and follows browser history', async ({ page }) => {
    await openPlayground(page);
    const links = await page.evaluate(async () => {
      const encode = async (src: string, theme: string): Promise<string> => {
        const bytes = new TextEncoder().encode(JSON.stringify({ src, opt: { theme } }));
        const stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream('deflate-raw'));
        const compressed = new Uint8Array(await new Response(stream).arrayBuffer());
        return btoa(String.fromCharCode(...compressed))
          .replace(/\+/g, '-')
          .replace(/\//g, '_')
          .replace(/=+$/, '');
      };
      return [
        await encode('flowchart LR\n First --> Link', 'nord'),
        await encode('flowchart TD\n Second --> Link', 'github-dark'),
      ];
    });
    const [first, second] = links;
    if (first === undefined || second === undefined) {
      throw new Error('expected two shared diagrams');
    }
    await page.evaluate((encoded) => {
      location.hash = `s=${encoded}`;
    }, first);
    await expect(page.locator('.cm-content')).toContainText('First --> Link');
    await expect(page.getByLabel('Theme')).toHaveValue('nord');
    await page.evaluate((encoded) => {
      location.hash = `s=${encoded}`;
    }, second);
    await expect(page.locator('.cm-content')).toContainText('Second --> Link');
    await expect(page.getByLabel('Theme')).toHaveValue('github-dark');
    await page.goBack();
    await expect(page.locator('.cm-content')).toContainText('First --> Link');
    await expect(page.getByLabel('Theme')).toHaveValue('nord');
    await page.evaluate(() => {
      location.hash = 's=bad-link';
    });
    await expect(page.locator('.cm-content')).toContainText(DEFAULT_FIRST_LINE);
    await expect(page.getByRole('status')).toContainText('This shared link is invalid or incomplete');
  });

  test('offers the URL when the clipboard refuses the write', async ({ page }) => {
    await page.addInitScript(() => {
      Object.defineProperty(navigator, 'clipboard', {
        value: { writeText: () => Promise.reject(new Error('denied')) },
      });
    });
    await openPlayground(page);
    await page.getByRole('button', { name: 'Copy link' }).click();
    await expect(page.getByRole('status')).toContainText(
      'Unable to copy automatically. Select and copy the URL below.',
    );
    const field = page.getByLabel('Shared link');
    await expect(field).toHaveAttribute('readonly', '');
    expect(await field.inputValue()).toContain('#s=');
  });

  test('loads the default sample and says so for an invalid link', async ({ page }) => {
    await page.goto('./#s=%%%not-a-link');
    await expect(page.getByRole('status')).toContainText(
      'This shared link is invalid or incomplete; the default sample was loaded.',
    );
    await expect(page.locator('.cm-content')).toContainText(DEFAULT_FIRST_LINE);
  });

  test('follows shared links opened in the same tab', async ({ page }) => {
    await openPlayground(page);
    const encoded = await encodeShare({
      src: 'flowchart TB\n  P --> Q\n',
      opt: { theme: 'nord', background: null, charset: 'ascii', max_width: null },
    });
    await page.goto(`./#s=${encoded}`);
    await expect(page.locator('.cm-content')).toContainText('P --> Q');
    await expect(page.getByLabel('Theme')).toHaveValue('nord');
    await page.getByRole('tab', { name: 'Text' }).click();
    await expect(page.getByLabel('Charset')).toHaveValue('ascii');
    await page.goto('./#s=%%%not-a-link');
    await expect(page.getByRole('status')).toContainText(
      'This shared link is invalid or incomplete; the default sample was loaded.',
    );
    await expect(page.locator('.cm-content')).toContainText(DEFAULT_FIRST_LINE);
    await expect(page.getByLabel('Theme')).toHaveValue('elegant-light');
  });

  test('applies the newest link when the hash changes during the first decode', async ({ page }) => {
    await page.addInitScript(() => {
      const Native = window.DecompressionStream;
      let release: () => void = () => {};
      const gate = new Promise<void>((resolve) => {
        release = resolve;
      });
      Object.assign(window, { releaseFirstDecode: () => release(), firstDecodeStarted: false });
      let first = true;
      window.DecompressionStream = class extends Native {
        constructor(format: CompressionFormat) {
          super(format);
          if (!first) {
            return;
          }
          first = false;
          Object.assign(window, { firstDecodeStarted: true });
          const held = new TransformStream<Uint8Array, Uint8Array>({
            async transform(chunk, controller) {
              await gate;
              controller.enqueue(chunk);
            },
          });
          const readable = super.readable.pipeThrough(held);
          Object.defineProperty(this, 'readable', { value: readable });
        }
      };
    });
    const share = (src: string, theme: string) =>
      encodeShare({ src, opt: { theme, background: null, charset: 'unicode', max_width: null } });
    const first = await share('flowchart LR\n  Old --> Link\n', 'nord');
    const second = await share('flowchart TD\n  New --> Link\n', 'github-dark');
    await page.goto(`./#s=${first}`);
    await page.waitForFunction(() => (window as unknown as { firstDecodeStarted: boolean }).firstDecodeStarted);
    await page.evaluate((encoded) => {
      location.hash = `s=${encoded}`;
    }, second);
    await page.evaluate(() => (window as unknown as { releaseFirstDecode: () => void }).releaseFirstDecode());
    await expect(page.locator('.cm-content')).toContainText('New --> Link');
    await expect(page.getByLabel('Theme')).toHaveValue('github-dark');
    expect(page.url()).toContain(`#s=${second}`);
  });

  test('checks and fixes the text the editor holds when a link has CRLF line endings', async ({ page }) => {
    const encoded = await encodeShare({
      src: 'flowchart LR\r\n  A -> B\r\n  C -> D\r\n',
      opt: { theme: 'elegant-light', background: null, charset: 'unicode', max_width: null },
    });
    await page.goto(`./#s=${encoded}`);
    const problems = page.locator('.problem[data-code="flowchart/arrow-invalid"]');
    await expect(problems).toHaveCount(2);
    await expect(page.locator('.cm-lintRange-error')).toHaveText(['->', '->']);
    await problems.nth(1).click();
    await page.locator('.cm-content').focus();
    await page.keyboard.press('ControlOrMeta+.');
    await expect(page.getByTestId('message')).toHaveText('Applied quick fix: Replace -> with -->.');
    await expect(page.locator('.cm-line')).toHaveText(['flowchart LR', '  A -> B', '  C --> D', '']);
  });
});

test.describe('layout', () => {
  for (const width of [320, 390, 640]) {
    test(`has no horizontal scroll at ${width} px`, async ({ page }) => {
      await page.setViewportSize({ width, height: 800 });
      await openPlayground(page);
      const overflow = await page.evaluate(
        () => document.documentElement.scrollWidth - document.documentElement.clientWidth,
      );
      expect(overflow).toBeLessThanOrEqual(0);
    });
  }

  test('uses two columns and side-by-side panes from 1024 px', async ({ page }) => {
    await page.setViewportSize({ width: 1280, height: 900 });
    await openPlayground(page);
    const columns = await page
      .locator('.layout')
      .evaluate((element) => getComputedStyle(element).gridTemplateColumns.split(' ').map(Number.parseFloat));
    expect(columns).toHaveLength(2);
    expect(Math.abs((columns[1] ?? 0) / (columns[0] ?? 1) - 1.5)).toBeLessThan(0.02);
    const go = await pane(page, 'go').boundingBox();
    const rust = await pane(page, 'rust').boundingBox();
    expect(go && rust && Math.abs(go.y - rust.y) < 1 && rust.x > go.x + go.width / 2).toBe(true);
  });

  test('shows initial diagram and first editable line together at 1280x720 and offers exact-byte export', async ({
    page,
  }) => {
    await page.setViewportSize({ width: 1280, height: 720 });
    await page.goto('./');
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await expect(page.locator('.cm-line').first()).toBeInViewport();
    await expect(pane(page, 'rust').locator('img')).toBeInViewport();

    const exportBtn = pane(page, 'rust').getByTestId('export-output');
    await expect(exportBtn).toHaveText('Save SVG');
    await expect(exportBtn).toBeEnabled();
    const [download] = await Promise.all([page.waitForEvent('download'), exportBtn.click()]);
    expect(download.suggestedFilename()).toBe('diagram.svg');
  });

  test('switches cleanly between Source and Preview below 1024 px while preserving editor state and diagnostic jump', async ({
    page,
  }) => {
    await page.setViewportSize({ width: 768, height: 800 });
    await page.goto('./');
    const switcher = page.getByRole('group', { name: 'Workspace view' });
    const sourceToggle = switcher.getByRole('button', { name: 'Source', exact: true });
    const previewToggle = switcher.getByRole('button', { name: 'Preview', exact: true });
    await expect(sourceToggle).toHaveAttribute('aria-pressed', 'true');
    await expect(page.locator('section.source')).toBeVisible();
    await expect(page.locator('section.output')).toBeHidden();

    await setSource(page, BROKEN_SOURCE);
    await expect(page.getByRole('button', { name: /^Rust error / })).toBeVisible();
    await previewToggle.click();
    await expect(previewToggle).toHaveAttribute('aria-pressed', 'true');
    await expect(page.locator('section.output')).toBeVisible();
    await expect(page.locator('section.source')).toBeHidden();

    await page.getByRole('button', { name: /^Rust error / }).click();
    await expect(sourceToggle).toHaveAttribute('aria-pressed', 'true');
    await expect(page.locator('section.source')).toBeVisible();
    await expect(page.locator('.cm-content')).toBeFocused();
  });
});

test.describe('keyboard and focus', () => {
  test('starts at the skip link and reaches the editor', async ({ page }) => {
    await openPlayground(page);
    await page.keyboard.press('Tab');
    await expect(page.getByRole('link', { name: 'Skip to editor' })).toBeFocused();
    await page.keyboard.press('Enter');
    await expect(page.locator('.cm-content')).toBeFocused();
  });

  test('tabs follow the ARIA tab pattern with one tab stop', async ({ page }) => {
    await openPlayground(page);
    await expect(page.locator('[role=tab][tabindex="0"]')).toHaveCount(1);
    await page.getByRole('tab', { name: 'SVG' }).focus();
    const selected = async (name: string) => {
      const tab = page.getByRole('tab', { name, exact: true });
      await expect(tab).toHaveAttribute('aria-selected', 'true');
      await expect(tab).toBeFocused();
    };
    await page.keyboard.press('ArrowRight');
    await selected('Text');
    await page.keyboard.press('End');
    await selected('Diagnostics JSON');
    await page.keyboard.press('ArrowRight');
    await selected('SVG');
    await page.keyboard.press('ArrowLeft');
    await selected('Diagnostics JSON');
    await page.keyboard.press('Home');
    await selected('SVG');
    await expect(page.getByRole('tabpanel')).toHaveAttribute('aria-labelledby', 'tab-svg');
    await expect(page.locator('[role=tab][tabindex="0"]')).toHaveCount(1);
  });

  test('the engine radios switch panes with the arrow keys', async ({ page }) => {
    await openPlayground(page);
    const fieldset = page.getByRole('group', { name: 'Engine' });
    await expect(fieldset.getByRole('radio', { name: 'Compare' })).toBeChecked();
    await fieldset.getByRole('radio', { name: 'Compare' }).focus();
    await page.keyboard.press('ArrowLeft');
    await expect(fieldset.getByRole('radio', { name: 'Go', exact: true })).toBeChecked();
    await expect(pane(page, 'rust')).toHaveCount(0);
    await expect(pane(page, 'go').locator('img')).toBeVisible();
    await page.keyboard.press('ArrowLeft');
    await expect(fieldset.getByRole('radio', { name: 'Rust' })).toBeChecked();
    await expect(pane(page, 'go')).toHaveCount(0);
    await expect(comparison(page)).toHaveCount(0);
  });

  test('every focus stop shows a 2 px accent outline with a 4 px offset', async ({ page }) => {
    await openPlayground(page);
    await setSource(page, BROKEN_SOURCE);
    await expect(page.getByRole('button', { name: /^Go and Rust error / })).toBeVisible();
    await page.locator('a.skip').focus();
    const failures: string[] = [];
    for (let stop = 0; stop < 30; stop += 1) {
      if (stop > 0) {
        await page.keyboard.press('Tab');
      }
      const inEditor = await page.evaluate(() => document.activeElement?.classList.contains('cm-content') === true);
      if (inEditor) {
        await expect(page.locator('.cm-editor.cm-focused')).toHaveCount(1);
      }
      const result = await page.evaluate(() => {
        const active = document.activeElement as HTMLElement | null;
        if (active === null || active === document.body) {
          return null;
        }
        const target = active.classList.contains('cm-content') ? (active.closest('.cm-editor') as HTMLElement) : active;
        const style = getComputedStyle(target);
        const accent = getComputedStyle(document.documentElement).getPropertyValue('--emd-accent').trim();
        const probe = document.createElement('span');
        probe.style.color = accent;
        document.body.append(probe);
        const expected = getComputedStyle(probe).color;
        probe.remove();
        return {
          label: `${active.tagName.toLowerCase()} ${active.getAttribute('aria-label') ?? active.textContent?.slice(0, 24) ?? ''}`,
          style: style.outlineStyle,
          width: style.outlineWidth,
          offset: style.outlineOffset,
          color: style.outlineColor,
          expected,
        };
      });
      if (result === null) {
        continue;
      }
      if (
        result.style === 'none' ||
        result.width !== '2px' ||
        result.offset !== '4px' ||
        result.color !== result.expected
      ) {
        failures.push(JSON.stringify(result));
      }
    }
    expect(failures).toEqual([]);
  });

  test('every control is at least 24 by 24 CSS pixels', async ({ page }) => {
    await openPlayground(page);
    const small = await page.evaluate(() =>
      [...document.querySelectorAll('button, select, input, a[href]')]
        .map((element) => ({ name: element.outerHTML.slice(0, 80), box: element.getBoundingClientRect() }))
        .filter(({ box }) => box.width > 0 && box.height > 0 && (box.width < 24 || box.height < 24))
        .map(({ name, box }) => `${name} ${box.width}x${box.height}`),
    );
    expect(small).toEqual([]);
  });
});

test.describe('motion', () => {
  test('transitions name four properties and last 120 ms', async ({ page }) => {
    await openPlayground(page);
    const style = await page.getByRole('button', { name: 'Copy link' }).evaluate((element) => ({
      property: getComputedStyle(element).transitionProperty,
      duration: getComputedStyle(element).transitionDuration,
      timing: getComputedStyle(element).transitionTimingFunction,
    }));
    expect(style.property).toBe('color, background-color');
    expect(style.duration).toBe('0.12s, 0.12s');
    expect(style.timing).toBe('cubic-bezier(0.2, 0, 0, 1), cubic-bezier(0.2, 0, 0, 1)');
  });

  test('every transition and animation lasts 0 s under reduced motion', async ({ page }) => {
    await page.emulateMedia({ reducedMotion: 'reduce' });
    await openPlayground(page);
    await setSource(page, BROKEN_SOURCE);
    const offenders = await page.evaluate(() => {
      const found: string[] = [];
      for (const element of document.querySelectorAll('*')) {
        const style = getComputedStyle(element);
        for (const value of [style.transitionDuration, style.animationDuration]) {
          if (value.split(',').some((part) => Number.parseFloat(part) !== 0)) {
            found.push(`${element.tagName.toLowerCase()}.${element.className} ${value}`);
          }
        }
      }
      return found;
    });
    expect(offenders).toEqual([]);
  });
});

test.describe('contrast', () => {
  for (const scheme of ['light', 'dark'] as const) {
    test(`text reaches 4.5:1 and control edges 3:1 in the ${scheme} scheme`, async ({ page }) => {
      await page.emulateMedia({ colorScheme: scheme });
      await openPlayground(page);
      await setSource(page, BROKEN_SOURCE);
      await expect(page.getByRole('button', { name: /^Go and Rust error / })).toBeVisible();
      await expect(page.getByText('Showing the last valid revision')).toHaveCount(2);
      const failures = await page.evaluate(() => {
        type Rgba = [number, number, number, number];
        const parse = (value: string): Rgba => {
          const match = value.match(/rgba?\(([^)]+)\)/);
          if (match === null) {
            return [0, 0, 0, 0];
          }
          const parts = (match[1] ?? '')
            .split(/[ ,/]+/)
            .filter(Boolean)
            .map(Number);
          return [parts[0] ?? 0, parts[1] ?? 0, parts[2] ?? 0, parts[3] ?? 1];
        };
        const over = (top: Rgba, bottom: Rgba): Rgba => {
          const alpha = top[3] + bottom[3] * (1 - top[3]);
          if (alpha === 0) {
            return [0, 0, 0, 0];
          }
          const mix = (a: number, b: number) => (a * top[3] + b * bottom[3] * (1 - top[3])) / alpha;
          return [mix(top[0], bottom[0]), mix(top[1], bottom[1]), mix(top[2], bottom[2]), alpha];
        };
        const background = (element: Element | null): Rgba => {
          const layers: Rgba[] = [];
          for (let node = element; node !== null; node = node.parentElement) {
            const layer = parse(getComputedStyle(node).backgroundColor);
            if (layer[3] > 0) {
              layers.push(layer);
              if (layer[3] === 1) {
                break;
              }
            }
          }
          return layers.reduceRight((below, layer) => over(layer, below), [255, 255, 255, 1] as Rgba);
        };
        const luminance = (color: Rgba): number => {
          const linear = color.slice(0, 3).map((channel) => {
            const value = channel / 255;
            return value <= 0.04045 ? value / 12.92 : ((value + 0.055) / 1.055) ** 2.4;
          });
          return 0.2126 * (linear[0] ?? 0) + 0.7152 * (linear[1] ?? 0) + 0.0722 * (linear[2] ?? 0);
        };
        const ratio = (a: Rgba, b: Rgba): number => {
          const [high, low] = [luminance(a), luminance(b)].sort((x, y) => y - x);
          return ((high ?? 0) + 0.05) / ((low ?? 0) + 0.05);
        };
        const visible = (element: Element): boolean => {
          const box = element.getBoundingClientRect();
          const style = getComputedStyle(element);
          return box.width > 0 && box.height > 0 && style.visibility !== 'hidden' && style.display !== 'none';
        };
        const name = (element: Element): string =>
          `${element.tagName.toLowerCase()}.${element.className} "${(element.textContent ?? '').trim().slice(0, 30)}"`;
        const problems: string[] = [];
        const textSelector =
          'h1, h2, h3, p, legend, label, button, select, [role=tab], pre, code, dt, dd, .cm-line, .cm-gutterElement, .severity, .counts span, .engine-status > span';
        for (const element of document.querySelectorAll(textSelector)) {
          const hasText = [...element.childNodes].some(
            (child) => child.nodeType === Node.TEXT_NODE && (child.textContent ?? '').trim() !== '',
          );
          if (!hasText || !visible(element)) {
            continue;
          }
          const measured = ratio(parse(getComputedStyle(element).color), background(element));
          if (measured < 4.5) {
            problems.push(`text ${name(element)} ${measured.toFixed(2)}`);
          }
        }
        const edgeSelector =
          'button, select, input[type=text], .cm-editor, .scroll, .sample, .fallback, .pane .failure';
        for (const element of document.querySelectorAll(edgeSelector)) {
          if (!visible(element)) {
            continue;
          }
          const style = getComputedStyle(element);
          const border = parse(style.borderTopColor);
          if (border[3] === 0 || style.borderTopWidth === '0px' || style.borderTopStyle === 'none') {
            continue;
          }
          const measured = ratio(border, background(element.parentElement));
          if (measured < 3) {
            problems.push(`edge ${name(element)} ${measured.toFixed(2)}`);
          }
        }
        const selectedTab = document.querySelector('[role=tab][aria-selected=true]');
        if (selectedTab !== null) {
          const measured = ratio(
            parse(getComputedStyle(selectedTab).borderBottomColor),
            background(selectedTab.parentElement),
          );
          if (measured < 3) {
            problems.push(`selected tab ${measured.toFixed(2)}`);
          }
        }
        for (const marker of document.querySelectorAll('.cm-lint-marker')) {
          const measured = ratio(parse(getComputedStyle(marker).backgroundColor), background(marker.parentElement));
          if (measured < 3) {
            problems.push(`lint marker ${measured.toFixed(2)}`);
          }
        }
        return problems;
      });
      expect(failures).toEqual([]);
    });
  }
});

test.describe('first paint without scripts', () => {
  test.use({ javaScriptEnabled: false });

  test('serves the prerendered page', async ({ page }) => {
    await page.goto('./');
    await expect(page.getByRole('main')).toHaveCount(1);
    await expect(page.getByRole('heading', { level: 1, name: 'Elegant Mermaid' })).toBeVisible();
    await expect(
      page.getByText('Render and compare Mermaid diagrams locally in your browser; source is never uploaded.'),
    ).toBeVisible();
    await expect(page.getByRole('link', { name: 'Skip to editor' })).toHaveAttribute('href', '#editor');
    const firstFocusable = await page.evaluate(
      () =>
        document.querySelector('a[href], button:not([disabled]), input:not([disabled]), select, [tabindex="0"]')
          ?.textContent,
    );
    expect(firstFocusable).toBe('Skip to editor');
    await expect(page.getByLabel('Mermaid source')).toContainText(DEFAULT_FIRST_LINE);
    await expect(page.getByRole('radio', { name: 'Rust' })).toBeChecked();
    await expect(page.getByRole('tab', { name: 'SVG' })).toHaveAttribute('aria-selected', 'true');
    const sample = page.getByLabel(SAMPLE_OUTPUT);
    await expect(sample).toBeVisible();
    for (const rendered of ['┌', 'Start', 'Choice', 'Done']) {
      await expect(sample).toContainText(rendered);
    }
    await expect(sample).not.toContainText('Engines are loading.');
    await expect(page.getByRole('status')).toBeEmpty();
    await expect(page.locator('noscript p')).toHaveText(
      'This playground needs JavaScript to render your edits; the sample source and output remain available.',
    );
  });
});
