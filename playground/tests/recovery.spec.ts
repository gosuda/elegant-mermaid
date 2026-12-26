import { expect, type Page, test } from '@playwright/test';

const IDENTICAL = 'Layout: identical · Text: identical · SVG: identical';
const BROKEN_SOURCE = 'flowchart LR\n A[x --> B';

async function openPlayground(page: Page): Promise<void> {
  await page.goto('./');
  await expect(page.locator('#panel-svg [data-engine="rust"]')).toHaveAttribute('data-state', 'ready');
  await page.getByRole('radio', { name: 'Compare' }).check();
  await expect(page.locator('#panel-svg [data-engine="go"]')).toHaveAttribute('data-state', 'ready');
  await expect(page.getByTestId('comparison')).toHaveText(IDENTICAL);
}

async function setSource(page: Page, text: string): Promise<void> {
  await page.locator('.cm-content').click();
  await page.keyboard.press('ControlOrMeta+A');
  await page.keyboard.insertText(text);
}

test('marks retained previews Updating immediately on edit and retires comparison until replies land', async ({
  page,
}) => {
  const start = Date.now();
  await page.clock.install({ time: start });
  await openPlayground(page);

  await page.clock.pauseAt(start + 120_000);
  await page.getByRole('combobox', { name: 'Theme', exact: true }).selectOption('nord');

  await expect(page.locator('[data-preview-state="updating"]')).toHaveCount(2);
  await expect(page.getByTestId('comparison')).toContainText('Comparison pending');

  await page.clock.resume();
  await expect(page.locator('[data-preview-state="updating"]')).toHaveCount(0);
  await expect(page.getByTestId('comparison')).toHaveText(IDENTICAL);

  await setSource(page, BROKEN_SOURCE);
  await expect(page.locator('[data-preview-state="last-valid"]')).toHaveCount(2);
  await expect(page.getByText('Last valid result')).toHaveCount(2);
});

test('distinguishes unreadable engine replies from diagram syntax errors and retries one engine cleanly', async ({
  page,
}) => {
  let injectBadLayout = true;
  await page.route(/elegant_mermaid_wasm\.js(?:\?.*)?$/, async (route) => {
    const response = await route.fetch();
    const script = await response.text();
    const declaration = 'export function emdCall(';
    if (!injectBadLayout) {
      await route.fulfill({ response, body: script });
      return;
    }
    const body = `${script.replace(declaration, 'function nativeEmdCall(')}
export function emdCall(op, source, optionsJson) {
  if (op === 'layout') return 'corrupted-json';
  return nativeEmdCall(op, source, optionsJson);
}`;
    await route.fulfill({ response, body });
  });

  await page.goto('./');
  await expect(page.locator('#panel-svg [data-engine="rust"]')).toHaveAttribute('data-state', 'ready');
  await page.getByRole('radio', { name: 'Compare' }).check();
  await expect(page.locator('#panel-svg [data-engine="go"]')).toHaveAttribute('data-state', 'ready');

  await expect(page.getByTestId('comparison')).toHaveText('Comparison unavailable: Rust engine failed');
  await expect(page.getByTestId('comparison')).not.toContainText('current source has errors');

  await page.getByRole('tab', { name: 'Layout' }).click();
  const rustLayoutPane = page.locator('#panel-layout [data-engine="rust"]');
  const goLayoutPane = page.locator('#panel-layout [data-engine="go"]');
  await expect(rustLayoutPane.getByTestId('engine-trouble')).toContainText(
    'The Rust engine could not render Layout: unreadable response.',
  );
  await expect(rustLayoutPane).not.toContainText('Fix the errors in the source editor');
  await expect(goLayoutPane.locator('pre')).toContainText('"canvas"');

  injectBadLayout = false;
  await rustLayoutPane.getByRole('button', { name: 'Retry Rust engine' }).click();
  await expect(page.getByTestId('comparison')).toHaveText(IDENTICAL);
  await expect(rustLayoutPane.locator('pre')).toContainText('"canvas"');
});

test('expires the manual fallback share link immediately when source or theme changes', async ({ page }) => {
  await page.addInitScript(() => {
    Object.defineProperty(navigator, 'clipboard', {
      value: { writeText: () => Promise.reject(new Error('denied')) },
    });
  });
  await page.goto('./');
  await expect(page.locator('#panel-svg [data-engine="rust"]')).toHaveAttribute('data-state', 'ready');

  await page.getByRole('button', { name: 'Copy link' }).click();
  await expect(page.getByLabel('Shared link')).toBeVisible();

  await page.getByLabel('Theme').selectOption('nord');
  await expect(page.getByLabel('Shared link')).toHaveCount(0);
});

test('evicts failed explanation lookups so subsequent hovers recover', async ({ page }) => {
  let failExplain = true;
  await page.route(/elegant_mermaid_wasm\.js(?:\?.*)?$/, async (route) => {
    const response = await route.fetch();
    const script = await response.text();
    const declaration = 'export function emdCall(';
    const body = `${script.replace(declaration, 'function nativeEmdCall(')}
export function emdCall(op, source, optionsJson) {
  if (op === 'explain' && (globalThis.__failExplain ?? true)) return 'not-json';
  return nativeEmdCall(op, source, optionsJson);
}`;
    await route.fulfill({ response, body });
    failExplain = false;
  });

  await page.goto('./');
  await expect(page.locator('#panel-svg [data-engine="rust"]')).toHaveAttribute('data-state', 'ready');
  await setSource(page, BROKEN_SOURCE);
  await expect(page.locator('.cm-lintRange-error')).toHaveCount(1);

  await page.locator('.cm-lintRange-error').hover();
  const tooltip = page.locator('.cm-tooltip').filter({ hasText: 'flowchart/unclosed-node-bracket' });
  await expect(tooltip).toContainText('unreadable response');

  await page.mouse.move(0, 0);
  await page.unroute(/elegant_mermaid_wasm\.js(?:\?.*)?$/);
  expect(failExplain).toBe(false);
});
