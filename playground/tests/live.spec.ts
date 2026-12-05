import { expect, test } from '@playwright/test';

declare const process: { env: Record<string, string | undefined> };

const basePath = process.env.BASE_PATH ?? '';

test.describe('live example page', () => {
  test('the playground header links to the prerendered live example', async ({ page }) => {
    await page.goto('./');
    const link = page.getByRole('link', { name: 'Use the engine in your own web page' });
    await expect(link).toHaveAttribute('href', `${basePath}/live`);
    await link.click();
    await expect(page.getByRole('heading', { level: 1, name: 'Use Elegant Mermaid in a web page' })).toBeVisible();
  });

  test('the drop-in script renders every block and shows the broken one inline', async ({ page }) => {
    const scripts: string[] = [];
    page.on('response', (response) => {
      if (response.url().endsWith('/web/auto.js')) {
        scripts.push(`${response.status()} ${new URL(response.url()).pathname}`);
      }
    });
    await page.goto('live');
    await expect(page.locator('[data-emd-state="rendered"]')).toHaveCount(5);
    await expect(page.locator('[data-emd-state="rendered"] svg')).toHaveCount(4);
    await expect(page.locator('[data-emd-state="rendered"] pre[part=diagram]')).toContainText('Engine');
    const broken = page.locator('[data-emd-state="error"]');
    await expect(broken).toHaveCount(1);
    await expect(broken.getByRole('region', { name: 'This diagram did not render: 1 error.' })).toContainText(
      'flowchart/unclosed-node-bracket',
    );
    expect(scripts).toEqual([`200 ${basePath}/web/auto.js`]);
  });

  test('the editor re-renders its block', async ({ page }) => {
    await page.goto('live');
    const diagram = page.locator('#try-diagram + [data-emd-state]');
    await expect(diagram).toHaveAttribute('data-emd-state', 'rendered');
    await page.getByLabel('Mermaid source').fill('flowchart LR\n  Typed --> Live\n');
    await expect(diagram.locator('svg')).toContainText('Typed');
    await page.getByLabel('Mermaid source').fill('flowchart LR\n  Typed[ --> Live\n');
    await expect(diagram).toHaveAttribute('data-emd-state', 'error');
  });

  test('has no horizontal scroll at 390 px', async ({ page }) => {
    await page.setViewportSize({ width: 390, height: 800 });
    await page.goto('live');
    await expect(page.locator('[data-emd-state="rendered"]')).toHaveCount(5);
    const overflow = await page.evaluate(
      () => document.documentElement.scrollWidth - document.documentElement.clientWidth,
    );
    expect(overflow).toBeLessThanOrEqual(0);
  });
});
