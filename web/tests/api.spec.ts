import { expect, test } from '@playwright/test';
import type * as Emd from '../src/index.js';
import { cli, cliDiagnostics } from './cli.js';

const MODULE = '/dist/index.js';
const FLOWCHART = 'flowchart LR\n  A[Start] --> B{Choice}\n  B -->|yes| C[Done]\n';
const ARROW = 'flowchart LR\n  A -> B\n';
const BROKEN = 'flowchart LR\n  A[Start --> B\n';
const TITLE_WARNING = { severity: { 'common/acc-title-missing': 'warning' } } as const;
const TITLE_ERROR = { severity: { 'common/acc-title-missing': 'error' } } as const;

declare global {
  interface Window {
    workers: number;
  }
}

test.beforeEach(async ({ page }) => {
  await page.addInitScript(() => {
    const Native = Worker;
    window.workers = 0;
    window.Worker = class extends Native {
      constructor(url: string | URL, options?: WorkerOptions) {
        super(url, options);
        window.workers += 1;
      }
    };
  });
  await page.goto('tests/fixtures/api.html');
});

test('the worker engine round-trips render, check, lint, and fix with the CLI bytes', async ({ page }) => {
  const results = await page.evaluate(
    async ({ module, flowchart, arrow, broken, titleWarning, titleError }) => {
      const emd: typeof Emd = await import(module);
      return {
        svg: await emd.render(flowchart),
        text: await emd.render(flowchart, { format: 'text' }),
        ascii: await emd.render(flowchart, { format: 'text', charset: 'ascii', maxWidth: 40 }),
        check: await emd.check(broken),
        lint: await emd.lint(flowchart),
        warning: await emd.lint(flowchart, titleWarning),
        error: await emd.lint(flowchart, titleError),
        fix: await emd.fix(arrow),
        unsafe: await emd.fix(broken, { unsafe: true }),
        version: await emd.version(),
        workers: window.workers,
      };
    },
    {
      module: MODULE,
      flowchart: FLOWCHART,
      arrow: ARROW,
      broken: BROKEN,
      titleWarning: TITLE_WARNING,
      titleError: TITLE_ERROR,
    },
  );
  expect(results.svg).toEqual({
    ok: true,
    format: 'svg',
    svg: cli(['render', '-e', 'svg', '-t', 'elegant-light'], FLOWCHART),
    diagnostics: [],
  });
  expect(results.svg.svg).toContain('<svg');
  expect(results.text.text).toBe(
    cli(['render', '-e', 'text', '--charset', 'unicode', '--color', 'never', '-t', 'elegant-light'], FLOWCHART),
  );
  expect(results.ascii.text).toBe(
    cli(
      ['render', '-e', 'text', '--charset', 'ascii', '--color', 'never', '--width', '40', '-t', 'elegant-light'],
      FLOWCHART,
    ),
  );
  expect(results.check.ok).toBe(false);
  expect(results.check.diagnostics).toEqual(cliDiagnostics('check', BROKEN));
  expect(results.check.diagnostics[0]?.code).toBe('flowchart/unclosed-node-bracket');
  expect(results.lint).toEqual({ ok: true, diagnostics: cliDiagnostics('lint', FLOWCHART) });
  expect(results.warning).toEqual({ ok: true, diagnostics: cliDiagnostics('lint', FLOWCHART, TITLE_WARNING) });
  expect(results.warning.diagnostics.map(({ code, severity }) => `${severity} ${code}`)).toEqual([
    'warning common/acc-title-missing',
  ]);
  expect(results.error).toEqual({ ok: false, diagnostics: cliDiagnostics('lint', FLOWCHART, TITLE_ERROR) });
  expect(results.fix).toEqual({ source: 'flowchart LR\n  A --> B\n', applied: 1, diagnostics: [] });
  expect(results.fix.source).toBe(cli(['lint', '--fix', '-'], ARROW));
  expect(results.unsafe.applied).toBe(1);
  expect(results.unsafe.source).toBe(cli(['lint', '--fix', '--unsafe-fixes', '-'], BROKEN));
  expect(results.version).toBe(cli(['--version'], '').trimEnd());
  expect(results.workers).toBe(1);
});

test('the main-thread engine answers synchronously without a worker', async ({ page }) => {
  const results = await page.evaluate(
    async ({ module, flowchart, arrow }) => {
      const emd: typeof Emd = await import(module);
      const engine = await emd.init({ worker: false });
      const svg = engine.render(flowchart, { theme: 'github-dark' });
      return {
        synchronous: !(svg instanceof Promise),
        svg,
        fix: engine.fix(arrow),
        shared: (await emd.render(flowchart, { theme: 'github-dark' })).svg === svg.svg,
        workers: window.workers,
      };
    },
    { module: MODULE, flowchart: FLOWCHART, arrow: ARROW },
  );
  expect(results.synchronous).toBe(true);
  expect(results.svg.svg).toBe(cli(['render', '-e', 'svg', '-t', 'github-dark'], FLOWCHART));
  expect(results.fix.source).toBe('flowchart LR\n  A --> B\n');
  expect(results.shared).toBe(true);
  expect(results.workers).toBe(0);
});

test('a rejected option, a second init with other options, and a missing engine reject with a message', async ({
  page,
}) => {
  const messages = await page.evaluate(
    async ({ module, flowchart }) => {
      const emd: typeof Emd = await import(module);
      const reason = (promise: Promise<unknown>) =>
        promise.then(
          () => 'resolved',
          (error: unknown) => (error instanceof Error ? error.message : String(error)),
        );
      const missing = await reason(emd.init({ base: '/missing/' }));
      const recovered = await reason(emd.init());
      return {
        missing,
        recovered,
        conflict: await reason(emd.init({ worker: false })),
        option: await reason(emd.render(flowchart, { maxWidth: -1 })),
      };
    },
    { module: MODULE, flowchart: FLOWCHART },
  );
  expect(messages.missing).toMatch(/^elegant-mermaid: /);
  expect(messages.recovered).toBe('resolved');
  expect(messages.conflict).toMatch(/already initialised with worker true/);
  expect(messages.option).toBe('elegant-mermaid: invalid option: max_width');
});
