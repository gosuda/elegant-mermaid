import { expect, type Page, test } from '@playwright/test';

const BROKEN_SOURCE = 'flowchart LR\n A[x --> B';
const SAFE_FIX_SOURCE = 'flowchart LR\n A -> B';

async function openPlayground(page: Page, compare = true): Promise<void> {
  await page.goto('./');
  await expect(page.locator('[data-engine="rust"]').first()).toHaveAttribute('data-state', 'ready');
  if (compare) {
    await page.getByRole('radio', { name: 'Compare' }).check();
    await expect(page.locator('[data-engine="go"]').first()).toHaveAttribute('data-state', 'ready');
  }
}

async function setSource(page: Page, text: string): Promise<void> {
  await page.locator('.cm-content').click();
  await page.keyboard.press('ControlOrMeta+A');
  await page.keyboard.insertText(text);
}

async function faultRustLint(page: Page, mode: 'invalid' | 'different' | 'severity-disagreement'): Promise<void> {
  await page.route(/elegant_mermaid_wasm\.js(?:\?.*)?$/, async (route) => {
    const response = await route.fetch();
    const script = await response.text();
    const declaration = 'export function emdCall(';
    expect(script).toContain(declaration);
    const body = `${script.replace(declaration, 'function nativeEmdCall(')}
export function emdCall(op, source, optionsJson) {
  if (op === 'lint' && ${mode === 'invalid' ? 'true' : 'false'}) return 'invalid-json';
  if (op === 'lint' && ${mode === 'different' ? 'true' : 'false'}) {
    const answer = JSON.parse(nativeEmdCall(op, source, optionsJson));
    for (const diagnostic of answer.diagnostics) diagnostic.message += ' Rust difference';
    return JSON.stringify(answer);
  }
  if (op === 'lint' && ${mode === 'severity-disagreement' ? 'true' : 'false'}) {
    const answer = JSON.parse(nativeEmdCall(op, source, optionsJson));
    for (const diagnostic of answer.diagnostics) {
      diagnostic.severity = 'warning';
      diagnostic.fixes = [];
    }
    return JSON.stringify(answer);
  }
  return nativeEmdCall(op, source, optionsJson);
}`;
    await route.fulfill({ response, body });
  });
}

test('broken source gets exact inline and gutter diagnostics with rich hover explanations', async ({ page }) => {
  await openPlayground(page);
  await setSource(page, BROKEN_SOURCE);

  await expect(page.locator('.cm-lintRange-error')).toHaveCount(1);
  await expect(page.locator('.cm-lint-marker-error')).toHaveCount(1);
  const problem = page.locator('.problem[data-severity="error"]');
  await expect(problem).toContainText('flowchart/unclosed-node-bracket');
  await expect(problem).toContainText('2:');
  await expect(problem).toContainText('node bracket [ is never closed');

  await page.locator('.cm-lintRange-error').hover();
  const tooltip = page.locator('.cm-tooltip').filter({ hasText: 'flowchart/unclosed-node-bracket' });
  await expect(tooltip).toContainText('Add the closing bracket');
  await expect(tooltip).toContainText('rationale:');
  await expect(page.getByTestId('diagnostics-parity')).toHaveCount(0);
});

test('an unreadable lint response reports failure instead of a clean source', async ({ page }) => {
  await faultRustLint(page, 'invalid');
  await openPlayground(page);

  await expect(page.getByTestId('diagnostics-error')).toContainText(
    'The Rust engine could not check this source: unreadable response.',
  );
  await expect(page.getByText('Diagnostics unavailable.', { exact: true })).toBeVisible();
  await expect(page.getByText('No problems found.', { exact: true })).toHaveCount(0);
});

test('different current lint diagnostics show a parity warning', async ({ page }) => {
  await faultRustLint(page, 'different');
  await openPlayground(page);
  await setSource(page, SAFE_FIX_SOURCE);

  await expect(page.getByTestId('diagnostics-parity')).toContainText('Engine diagnostic parity warning');
  await expect(page.locator('.problem[data-code="flowchart/arrow-invalid"]')).toHaveCount(2);
});

test('exposes both severities and fix ownership when merged diagnostics disagree', async ({ page }) => {
  await faultRustLint(page, 'severity-disagreement');
  await openPlayground(page);
  await setSource(page, SAFE_FIX_SOURCE);

  await expect(page.getByTestId('diagnostics-parity')).toContainText('Engine diagnostic parity warning');
  await expect(page.locator('.problem[data-code="flowchart/arrow-invalid"]')).toHaveCount(1);
  await expect(page.getByTestId('diagnostic-disagreement')).toContainText('Go: error (fix) · Rust: warning');
  await expect(page.getByTestId('fix-owner')).toContainText('Fix from Go');
});

test('ControlOrMeta+. applies only the selected diagnostic safe fix', async ({ page }) => {
  await openPlayground(page);
  await setSource(page, `${SAFE_FIX_SOURCE}\n C[x --> D`);
  const quickFixProblem = page.locator('.problem[data-code="flowchart/arrow-invalid"]');
  await expect(quickFixProblem).toBeVisible();

  await quickFixProblem.click();
  await page.locator('.cm-content').focus();
  await page.keyboard.press('ControlOrMeta+.');

  await expect(page.locator('.cm-content')).toContainText('A --> B');
  await expect(page.locator('.cm-content')).toContainText('C[x --> D');
  await expect(page.getByTestId('message')).toContainText('Replace -> with -->');
});

test('Fix all safe issues repairs every safe diagnostic without applying unsafe suggestions', async ({ page }) => {
  await openPlayground(page);
  await setSource(page, 'flowchart LR\n A -> B\n B -> C\n  end\n');
  await expect(page.locator('.problem[data-code="flowchart/arrow-invalid"]')).toHaveCount(2);
  await expect(page.locator('li:has(.problem[data-code="flowchart/end-without-subgraph"])')).toContainText(
    'Unsafe suggestion',
  );

  await page.getByRole('button', { name: 'Fix all safe issues', exact: true }).click();

  await expect(page.locator('.cm-content')).toContainText('A --> B');
  await expect(page.locator('.cm-content')).toContainText('B --> C');
  await expect(page.locator('.cm-content')).toContainText('end');
  await expect(page.getByTestId('message')).toHaveText('Applied 2 fixes.');
});

test('F8 and Shift+F8 navigate next and previous problems', async ({ page }) => {
  await openPlayground(page);
  await setSource(page, `${SAFE_FIX_SOURCE}\n C[x --> D`);
  const problems = page.locator('.problem[data-code]');
  await expect(problems).toHaveCount(2);
  const firstCode = await problems.nth(0).getAttribute('data-code');
  const secondCode = await problems.nth(1).getAttribute('data-code');

  await page.locator('.cm-content').focus();
  await page.keyboard.press('F8');
  await expect(page.locator('.problem[aria-current="true"]')).toHaveAttribute('data-code', firstCode ?? '');
  await page.keyboard.press('F8');
  await expect(page.locator('.problem[aria-current="true"]')).toHaveAttribute('data-code', secondCode ?? '');
  await page.keyboard.press('Shift+F8');
  await expect(page.locator('.problem[aria-current="true"]')).toHaveAttribute('data-code', firstCode ?? '');
});

test('ControlOrMeta+Enter renders immediately and the status bar reports both engines', async ({ page }) => {
  await openPlayground(page);
  await setSource(page, 'flowchart LR\n Immediate --> Render');
  await expect(page.locator('.cm-line')).toHaveCount(2);
  await page.keyboard.press('ControlOrMeta+Enter');
  await expect(page.locator('.cm-line')).toHaveCount(2);

  const status = page.getByRole('contentinfo', { name: 'Playground status' });
  await expect(status.locator('[data-engine="go"]')).toContainText('Go ready');
  await expect(status.locator('[data-engine="rust"]')).toContainText('Rust ready');
  await expect(status.locator('[data-engine="go"]')).toContainText(/[0-9.]+ ms/);
  await expect(status.locator('[data-engine="rust"]')).toContainText(/[0-9.]+ ms/);
  await expect(page.locator('#panel-svg [data-engine="go"] img')).toHaveAttribute(
    'alt',
    /^Go: Mermaid flowchart diagram/,
  );
});
