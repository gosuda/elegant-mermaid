import { expect, type Locator, type Page, test } from '@playwright/test';

declare const process: { env: Record<string, string | undefined> };

const basePath = process.env.BASE_PATH ?? '';
const IDENTICAL = 'Layout: identical · Text: identical · SVG: identical';

type Engine = 'go' | 'rust';

function pane(page: Page, engine: Engine, tab = 'svg'): Locator {
  return page.locator(`#panel-${tab} [data-engine="${engine}"]`);
}

test.describe('example gallery', () => {
  test('renders every example in SVG, text, and versus modes', async ({ page }) => {
    await page.goto('./gallery');
    const cards = page.locator('article.example');
    await expect(cards).toHaveCount(11);
    for (const card of await cards.all()) {
      const image = card.locator('.render-stage img');
      await expect(image).toHaveCount(1);
      await image.scrollIntoViewIfNeeded();
      await expect
        .poll(() => image.evaluate((element) => (element as HTMLImageElement).naturalWidth))
        .toBeGreaterThan(0);

      await expect(card.locator('.source-output')).not.toBeEmpty();

      await card.getByRole('button', { name: 'Text', exact: true }).click();
      await expect(card.locator('.text-output')).toBeVisible();
      await expect(card.locator('.text-output')).not.toBeEmpty();
      await expect(card.getByRole('button', { name: 'Text', exact: true })).toHaveAttribute('aria-pressed', 'true');

      await card.getByRole('button', { name: 'Versus', exact: true }).click();
      const comparison = card.locator('.stage-scroll.compare img');
      await expect(comparison).toHaveCount(2);
      for (const reference of await comparison.all()) {
        await reference.scrollIntoViewIfNeeded();
        await expect
          .poll(() => reference.evaluate((element) => (element as HTMLImageElement).naturalWidth))
          .toBeGreaterThan(0);
      }
      await card.getByRole('button', { name: 'SVG', exact: true }).click();
      await expect(card.locator('.render-stage img')).toHaveCount(1);
    }
  });

  test('keeps independently selected card views when another card changes', async ({ page }) => {
    await page.goto('./gallery');
    const pipeline = page
      .locator('article.example')
      .filter({ has: page.getByRole('heading', { name: 'CI pipeline' }) });
    const release = page
      .locator('article.example')
      .filter({ has: page.getByRole('heading', { name: 'Korean release timeline' }) });

    await pipeline.getByRole('button', { name: 'Text', exact: true }).click();
    await expect(pipeline.getByRole('button', { name: 'Text', exact: true })).toHaveAttribute('aria-pressed', 'true');
    await release.getByRole('button', { name: 'Versus', exact: true }).click();

    await expect(pipeline.getByRole('button', { name: 'Text', exact: true })).toHaveAttribute('aria-pressed', 'true');
    await expect(pipeline.locator('.text-output')).toBeVisible();
    await expect(release.getByRole('button', { name: 'Versus', exact: true })).toHaveAttribute('aria-pressed', 'true');
    await expect(release.locator('.stage-scroll.compare')).toBeVisible();
  });

  test('expands the Mermaid source and toggles the SVG fit', async ({ page }) => {
    await page.goto('./gallery');
    const card = page.locator('article.example').first();
    await card.getByText('Mermaid source', { exact: true }).click();
    await expect(card.locator('.source-output')).toBeVisible();
    await expect(card.locator('.source-output')).toContainText('flowchart LR');
    await card.getByText('Mermaid source', { exact: true }).click();
    const fit = card.getByRole('button', { name: 'Fit to card', exact: true });
    await expect(fit).toHaveAttribute('aria-pressed', 'true');
    await fit.click();
    await expect(fit).toHaveAttribute('aria-pressed', 'false');
  });

  test('round-trips a gallery source through its playground link and restores gallery card and view on Back', async ({
    page,
  }) => {
    await page.goto('./gallery');
    const card = page
      .locator('article.example')
      .filter({ has: page.getByRole('heading', { name: 'Korean release timeline' }) });
    await card.getByRole('button', { name: 'Versus', exact: true }).click();
    await expect(card.getByRole('button', { name: 'Versus', exact: true })).toHaveAttribute('aria-pressed', 'true');
    expect(page.url()).toContain('view=versus#title-');

    const link = card.getByRole('link', { name: 'Open in playground' });
    expect(await link.getAttribute('href')).toMatch(new RegExp(`^${basePath}/#s=`));
    await link.click();
    await expect(pane(page, 'rust')).toHaveAttribute('data-state', 'ready');
    await expect(pane(page, 'go')).toHaveCount(0);
    await expect(page.locator('.cm-content')).toContainText('timeline');
    await expect(page.locator('.cm-content')).toContainText('제품 출시 계획 🚀');
    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(pane(page, 'go')).toHaveAttribute('data-state', 'ready');
    await expect(page.locator('[data-testid="comparison"]')).toHaveText(IDENTICAL);

    await page.goBack();
    const restoredCard = page
      .locator('article.example')
      .filter({ has: page.getByRole('heading', { name: 'Korean release timeline' }) });
    await expect(restoredCard.getByRole('button', { name: 'Versus', exact: true })).toHaveAttribute(
      'aria-pressed',
      'true',
    );
    await expect(restoredCard.getByRole('link', { name: 'Open in playground' })).toBeFocused();
  });

  test('keeps the gallery usable when loaded with an unknown card anchor', async ({ page }) => {
    await page.goto('./gallery?view=text#title-unknown-diagram');
    await expect(page.locator('article.example')).toHaveCount(11);
    await expect(page.locator('article.example').first().locator('.render-stage img')).toBeVisible();
  });

  test('reports the measurement host and npx timing boundary', async ({ page }) => {
    await page.goto('./gallery');
    const measurements = page.locator('#measurements');
    await expect(measurements).toContainText('npx launcher and package resolution check');
    await expect(measurements).toContainText('not isolated browser render times');
    await expect(measurements).toContainText('Node.js');
    await expect(measurements).toContainText('Hyperfine');
    await expect(measurements.getByRole('row', { name: /CI pipeline/ })).toHaveCount(1);
  });

  for (const width of [320, 390, 640]) {
    test(`has no horizontal scroll at ${width} px in versus mode`, async ({ page }) => {
      await page.setViewportSize({ width, height: 800 });
      await page.goto('./gallery');
      await page.locator('article.example').first().getByRole('button', { name: 'Versus', exact: true }).click();
      const overflow = await page.evaluate(
        () => document.documentElement.scrollWidth - document.documentElement.clientWidth,
      );
      expect(overflow).toBeLessThanOrEqual(0);
    });
  }
});

test.describe('gallery first paint without scripts', () => {
  test.use({ javaScriptEnabled: false });

  test('prerendered SVG cards explain that view controls need scripts', async ({ page }) => {
    await page.goto('./gallery');
    await expect(page.getByRole('heading', { level: 1, name: 'Diagram examples' })).toBeVisible();
    await expect(page.locator('article.example')).toHaveCount(11);
    await expect(page.locator('article.example').first().locator('.render-stage img')).toBeVisible();
    await expect(page.locator('noscript p')).toHaveText(
      'Scripts enable the view controls. SVG images and Mermaid sources remain available without them.',
    );
    for (const button of await page.locator('article.example').first().getByRole('button').all()) {
      await expect(button).toBeDisabled();
    }
  });
});
