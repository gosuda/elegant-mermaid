import { expect, type Locator, type Page, test } from '@playwright/test';

declare const process: { env: Record<string, string | undefined> };

const basePath = process.env.BASE_PATH ?? '';
const IDENTICAL = 'Layout: identical · Text: identical · SVG: identical';

type Engine = 'go' | 'rust';

function pane(page: Page, engine: Engine, tab = 'svg'): Locator {
  return page.locator(`#panel-${tab} [data-engine="${engine}"]`);
}

test.describe('pages deployment artifact smoke', () => {
  test('loads selected engine at deployment prefix and lazily loads Compare with versioned URLs', async ({ page }) => {
    const urls: string[] = [];
    page.on('request', (request) => urls.push(request.url()));

    await page.goto('./');
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await expect(pane(page, 'go')).toHaveCount(0);

    const initialEngineUrls = urls
      .map((url) => new URL(url))
      .filter((url) => /wasm_exec\.js$|\.wasm$|elegant_mermaid_wasm\.js$/.test(url.pathname));
    expect(new Set(initialEngineUrls.map((url) => url.pathname))).toEqual(
      new Set([`${basePath}/web/wasm/elegant_mermaid_wasm.js`, `${basePath}/web/wasm/elegant_mermaid_wasm_bg.wasm`]),
    );

    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
    await expect(page.getByTestId('comparison')).toHaveText(IDENTICAL);

    const allEngineUrls = urls
      .map((url) => new URL(url))
      .filter((url) => /wasm_exec\.js$|\.wasm$|elegant_mermaid_wasm\.js$/.test(url.pathname));
    expect(new Set(allEngineUrls.map((url) => url.pathname))).toEqual(
      new Set([
        `${basePath}/wasm/wasm_exec.js`,
        `${basePath}/wasm/emd-go.wasm`,
        `${basePath}/web/wasm/elegant_mermaid_wasm.js`,
        `${basePath}/web/wasm/elegant_mermaid_wasm_bg.wasm`,
      ]),
    );
    for (const url of allEngineUrls) {
      expect(url.searchParams.get('v') ?? '', `build version of ${url.pathname}`).not.toBe('');
    }
  });

  test('restores source from a gallery link under the deployment prefix', async ({ page }) => {
    await page.goto('./gallery');
    const card = page
      .locator('article.example')
      .filter({ has: page.getByRole('heading', { name: 'Korean release timeline' }) });
    const link = card.getByRole('link', { name: 'Open in playground' });
    expect(await link.getAttribute('href')).toMatch(new RegExp(`^${basePath}/#s=`));

    await link.click();
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await expect(page.locator('.cm-content')).toContainText('timeline');
    await expect(page.locator('.cm-content')).toContainText('제품 출시 계획 🚀');
  });

  test('recovers a failed engine request cleanly on retry', async ({ page }) => {
    let failOnce = true;
    await page.route(/\/web\/wasm\/elegant_mermaid_wasm_bg\.wasm(?:\?.*)?$/, async (route) => {
      if (failOnce) {
        failOnce = false;
        await route.abort('failed');
        return;
      }
      await route.continue();
    });

    await page.goto('./');
    const retry = page.getByRole('button', { name: 'Retry Rust engine' });
    await expect(retry).toBeVisible();
    await retry.click();
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
    await expect(page.getByTestId('comparison')).toHaveText(IDENTICAL);
  });
});
