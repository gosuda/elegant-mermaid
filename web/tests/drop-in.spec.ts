import { expect, type Locator, type Page, test } from '@playwright/test';
import { cli } from './cli.js';

/** The `div` right after a block that holds its shadow root. */
function host(page: Page, id: string): Locator {
  return page.locator(`#${id} + [data-emd-state]`);
}

async function svgStyle(block: Locator): Promise<string> {
  return block.locator('svg style').evaluate((style) => style.textContent ?? '');
}

/** The mutations of the page's structure, classes, and styles over ten frames from the next one; zero once it settles. */
function churn(page: Page): Promise<number> {
  return page.evaluate(
    () =>
      new Promise<number>((resolve) => {
        requestAnimationFrame(() => {
          let records = 0;
          const observer = new MutationObserver((batch) => {
            records += batch.length;
          });
          observer.observe(document.documentElement, {
            subtree: true,
            childList: true,
            attributes: true,
            attributeFilter: ['class', 'style'],
          });
          let frames = 10;
          const tick = (): void => {
            frames -= 1;
            if (frames > 0) {
              requestAnimationFrame(tick);
              return;
            }
            records += observer.takeRecords().length;
            observer.disconnect();
            resolve(records);
          };
          requestAnimationFrame(tick);
        });
      }),
  );
}

const FENCE = '<pre id="block">flowchart LR\n  A --&gt; B\n</pre>';

/**
 * Custom selectors that each match `#block` in `html`, a page change after which `#block` no longer matches, and a page
 * change after which it matches again; most changes touch another element, so only a search of the page finds them.
 */
const SELECTOR_CASES: readonly { selector: string; html: string; leave: () => void; enter: () => void }[] = [
  {
    selector: 'main > pre',
    html: `<main>${FENCE}</main>`,
    leave: () => {
      const section = document.createElement('section');
      document.querySelector('main')?.append(section);
      section.append(...document.querySelectorAll('#block'));
    },
    enter: () => document.querySelector('main')?.append(...document.querySelectorAll('#block')),
  },
  {
    selector: 'main > pre, main > div',
    html: `<main>${FENCE}</main>`,
    leave: () => {
      const section = document.createElement('section');
      document.querySelector('main')?.append(section);
      section.append(...document.querySelectorAll('#block'));
    },
    enter: () => document.querySelector('main')?.append(...document.querySelectorAll('#block')),
  },
  {
    selector: 'main > pre:last-child',
    html: `<main>${FENCE}</main>`,
    leave: () => {
      const extra = document.createElement('p');
      extra.id = 'extra';
      document.querySelector('main')?.append(extra);
    },
    enter: () => document.getElementById('extra')?.remove(),
  },
  {
    selector: 'pre:nth-child(2)',
    html: `<main><h2>Title</h2>${FENCE}</main>`,
    leave: () => {
      const extra = document.createElement('p');
      extra.id = 'extra';
      document.querySelector('main')?.prepend(extra);
    },
    enter: () => document.getElementById('extra')?.remove(),
  },
  {
    selector: 'pre:only-child',
    html: `<main>${FENCE}</main>`,
    leave: () => {
      const extra = document.createElement('p');
      extra.id = 'extra';
      document.querySelector('main')?.append(extra);
    },
    enter: () => document.getElementById('extra')?.remove(),
  },
  {
    selector: 'h2 + pre',
    html: `<main><h2>Title</h2>${FENCE}</main>`,
    leave: () => {
      const extra = document.createElement('p');
      extra.id = 'extra';
      document.querySelector('h2')?.after(extra);
    },
    enter: () => document.getElementById('extra')?.remove(),
  },
  {
    selector: 'h2 ~ pre',
    html: `<main><h2>Title</h2>${FENCE}</main>`,
    leave: () => document.getElementById('block')?.after(...document.querySelectorAll('h2')),
    enter: () => document.getElementById('block')?.before(...document.querySelectorAll('h2')),
  },
  {
    selector: 'main:has(> pre) > pre',
    html: `<main>${FENCE}</main>`,
    leave: () => document.body.append(...document.querySelectorAll('#block')),
    enter: () => document.querySelector('main')?.append(...document.querySelectorAll('#block')),
  },
  {
    selector: 'main:not(:has(div)) > pre',
    html: `<main>${FENCE}</main>`,
    leave: () => {
      const extra = document.createElement('div');
      extra.id = 'extra';
      document.querySelector('main')?.append(extra);
    },
    enter: () => document.getElementById('extra')?.remove(),
  },
  {
    selector: 'pre:not(:last-child)',
    html: `<main>${FENCE}<p id="extra">After</p></main>`,
    leave: () => document.getElementById('extra')?.remove(),
    enter: () => {
      const extra = document.createElement('p');
      extra.id = 'extra';
      document.querySelector('main')?.append(extra);
    },
  },
  {
    selector: '.on pre',
    html: `<main class="on">${FENCE}</main>`,
    leave: () => document.querySelector('main')?.classList.remove('on'),
    enter: () => document.querySelector('main')?.classList.add('on'),
  },
  {
    selector: 'main:has(.on) > pre',
    html: `<main><span class="on"></span>${FENCE}</main>`,
    leave: () => document.querySelector('span')?.classList.remove('on'),
    enter: () => document.querySelector('span')?.classList.add('on'),
  },
];

test.describe('the drop-in script', () => {
  test('renders every mermaid.js block and the Markdown fence on the page', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    const titles = {
      'pre-block': 'Mermaid flowchart diagram',
      'div-block': 'Mermaid sequence diagram',
      fence: 'Mermaid pie diagram',
      themed: 'Mermaid flowchart diagram',
    };
    for (const [id, title] of Object.entries(titles)) {
      const block = host(page, id);
      await expect(block).toHaveAttribute('data-emd-state', 'rendered');
      await expect(block.locator('svg')).toHaveCount(1);
      await expect(block.locator('svg title')).toHaveText(title);
      await expect(block).not.toHaveAttribute('aria-busy', 'true');
    }
    await expect(host(page, 'pre-block').getByRole('document')).toHaveAccessibleName('Mermaid flowchart diagram');
    expect(await svgStyle(host(page, 'themed'))).toContain('.emd-bg{fill:#0d1117}');
    const fill = (id: string) =>
      host(page, id)
        .locator('svg rect.emd-bg')
        .evaluate((rect) => getComputedStyle(rect).fill);
    expect(await fill('pre-block')).toBe('rgb(252, 252, 253)');
    expect(await fill('themed')).toBe('rgb(13, 17, 23)');
    const text = host(page, 'text-block');
    await expect(text).toHaveAttribute('data-emd-state', 'rendered');
    expect(await text.locator('pre[part=diagram]').evaluate((pre) => pre.textContent)).toBe(
      cli(
        ['render', '-e', 'text', '--charset', 'ascii', '--color', 'never', '-t', 'elegant-light'],
        'flowchart LR\n  A --> B\n',
      ),
    );
    expect(await page.locator('#pre-block').evaluate((pre) => pre.textContent)).toBe(
      'flowchart LR\n  A[Start] --> B{Choice}\n  B -->|yes| C[Done]\n',
    );
    await expect(page.locator('#pre-block')).toBeHidden();
  });

  test('shows the diagnostics of a broken block inline', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    const broken = host(page, 'broken');
    await expect(broken).toHaveAttribute('data-emd-state', 'error');
    const problem = broken.getByRole('region', { name: 'This diagram did not render: 1 error.' });
    await expect(problem).toBeVisible();
    await expect(problem.getByRole('listitem')).toHaveCount(1);
    await expect(problem.locator('[part=heading]')).toHaveText(
      'Error flowchart/unclosed-node-bracket at line 2, column 4',
    );
    await expect(problem.locator('[part=message]')).toHaveText('node bracket [ is never closed');
    await expect(problem.locator('[part=excerpt]')).toHaveText('2 |   A[Start --> B');
    await expect(problem.locator('mark')).toHaveText('[Start --> B');
    await expect(problem.locator('[part=help]')).toHaveText(
      'Help: Add the closing bracket that matches the opening bracket.',
    );
    await expect(host(page, 'bad-option')).toHaveAttribute('data-emd-state', 'error');
    await expect(host(page, 'bad-option').getByRole('region')).toHaveAccessibleName(
      'data-emd-format must be svg or text, not "png".',
    );
  });

  test('renders blocks added later and follows edits to a rendered block', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await expect(host(page, 'div-block')).toHaveAttribute('data-emd-state', 'rendered');
    const events = page.evaluate(
      () =>
        new Promise<{ ok: boolean; codes: string[] }>((resolve) => {
          document.addEventListener('emd-render', (event) => {
            if (event instanceof CustomEvent && event.target instanceof Element && event.target.id === 'late') {
              resolve({
                ok: event.detail.ok,
                codes: event.detail.diagnostics.map(({ code }: { code: string }) => code),
              });
            }
          });
        }),
    );
    await page.evaluate(() => {
      const late = document.createElement('div');
      late.className = 'mermaid';
      late.id = 'late';
      late.textContent = 'flowchart TD\n  Late --> Arrival\n';
      document.querySelector('main')?.append(late);
    });
    expect(await events).toEqual({ ok: true, codes: [] });
    await expect(host(page, 'late').locator('svg')).toContainText('Arrival');
    await page.evaluate(() => {
      const block = document.getElementById('div-block');
      if (block !== null) {
        block.textContent = 'flowchart LR\n  Edited --> Again\n';
      }
    });
    await expect(host(page, 'div-block').locator('svg')).toContainText('Edited');
    await expect(host(page, 'div-block').locator('svg title')).toHaveText('Mermaid flowchart diagram');
    await page.evaluate(() => document.getElementById('div-block')?.setAttribute('data-emd-format', 'text'));
    await expect(host(page, 'div-block').locator('pre[part=diagram]')).toContainText('Edited');
  });

  for (const [id, before, source, after] of [
    ['div-block', 'Mermaid sequence diagram', 'flowchart LR\n  Away --> Back\n', 'Mermaid flowchart diagram'],
    ['pre-block', 'Mermaid flowchart diagram', 'sequenceDiagram\n  Away->>Back: hi\n', 'Mermaid sequence diagram'],
  ] as const) {
    test(`renders #${id} again when it returns with a source edited while it was out of the page`, async ({ page }) => {
      await page.goto('tests/fixtures/drop-in.html');
      const block = host(page, id);
      await expect(block.locator('svg title')).toHaveText(before);
      const hosts = page.locator('[data-emd-state]');
      const count = await hosts.count();
      const detached = await page.evaluateHandle((name) => {
        const element = document.getElementById(name);
        element?.remove();
        return element;
      }, id);
      await expect(hosts).toHaveCount(count - 1);
      await detached.evaluate((element, text) => {
        if (element !== null) {
          element.textContent = text;
        }
      }, source);
      await detached.evaluate((element) => {
        if (element !== null) {
          document.querySelector('main')?.append(element);
        }
      });
      await expect(block.locator('svg title')).toHaveText(after);
      await expect(block.locator('svg')).toContainText('Back');
      await expect(block).toHaveAttribute('data-emd-state', 'rendered');
      await expect(hosts).toHaveCount(count);
    });
  }

  for (const [id, replaced, before] of [
    ['fence', '#fence > code', 'Mermaid pie diagram'],
    ['pre-block', '#pre-block', 'Mermaid flowchart diagram'],
  ] as const) {
    test(`renders one block when the page replaces ${replaced} after it rendered`, async ({ page }) => {
      await page.goto('tests/fixtures/drop-in.html');
      const block = host(page, id);
      await expect(block.locator('svg title')).toHaveText(before);
      const hosts = page.locator('[data-emd-state]');
      const count = await hosts.count();
      await page.evaluate((selector) => {
        const old = document.querySelector(selector);
        if (old === null) {
          return;
        }
        const fresh = document.createElement(old.localName);
        for (const { name, value } of old.attributes) {
          fresh.setAttribute(name, value);
        }
        fresh.textContent = 'sequenceDiagram\n  Old->>New: replaced\n';
        old.replaceWith(fresh);
      }, replaced);
      await expect(block.locator('svg title')).toHaveText('Mermaid sequence diagram');
      await expect(block.locator('svg')).toContainText('New');
      await expect(hosts).toHaveCount(count);
    });
  }

  for (const [where, kept] of [
    ['elsewhere', ['replacement', 'fence']],
    ['in place of its replacement', ['fence']],
  ] as const) {
    test(`renders a replaced fence again when the page puts the original back ${where}`, async ({ page }) => {
      await page.goto('tests/fixtures/drop-in.html');
      const titles = { replacement: 'Mermaid sequence diagram', fence: 'Mermaid pie diagram' };
      await expect(host(page, 'fence').locator('svg title')).toHaveText(titles.fence);
      const hosts = page.locator('[data-emd-state]');
      const count = await hosts.count();
      const original = await page.evaluateHandle(() => {
        const fence = document.getElementById('fence');
        const fresh = document.createElement('pre');
        fresh.id = 'replacement';
        const code = fresh.appendChild(document.createElement('code'));
        code.className = 'language-mermaid';
        code.textContent = 'sequenceDiagram\n  Old->>New: replaced\n';
        fence?.replaceWith(fresh);
        return fence;
      });
      await expect(host(page, 'replacement').locator('svg title')).toHaveText(titles.replacement);
      await expect(hosts).toHaveCount(count);
      await original.evaluate((fence, place) => {
        if (fence === null) {
          return;
        }
        if (place === 'elsewhere') {
          document.querySelector('main')?.append(fence);
        } else {
          document.getElementById('replacement')?.replaceWith(fence);
        }
      }, where);
      await expect(hosts).toHaveCount(count - 1 + kept.length);
      for (const id of kept) {
        await expect(host(page, id)).toHaveAttribute('data-emd-state', 'rendered');
        await expect(host(page, id).locator('svg title')).toHaveText(titles[id]);
      }
    });
  }

  test('shows the code block that replaces the Mermaid code of a rendered fence', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await expect(host(page, 'fence').locator('svg title')).toHaveText('Mermaid pie diagram');
    const hosts = page.locator('[data-emd-state]');
    const count = await hosts.count();
    await page.evaluate(() => {
      const plain = document.createElement('code');
      plain.className = 'language-js';
      plain.textContent = 'console.log("plain");';
      document.querySelector('#fence > code')?.replaceWith(plain);
    });
    await expect(hosts).toHaveCount(count - 1);
    await expect(page.locator('main > #fence > code')).toHaveText('console.log("plain");');
    await expect(page.locator('#fence')).toBeVisible();
  });

  test('follows the Mermaid code of a rendered fence into another pre', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await expect(host(page, 'fence').locator('svg title')).toHaveText('Mermaid pie diagram');
    const hosts = page.locator('[data-emd-state]');
    const count = await hosts.count();
    await page.evaluate(() => {
      const moved = document.createElement('pre');
      moved.id = 'moved';
      moved.append(...document.querySelectorAll('#fence > code'));
      document.querySelector('main')?.append(moved);
    });
    await expect(host(page, 'moved').locator('svg title')).toHaveText('Mermaid pie diagram');
    await expect(hosts).toHaveCount(count);
    await expect(page.locator('main > #fence')).toBeEmpty();
  });

  for (const [where, fences] of [
    ['drops the fence', []],
    ['moves the fence elsewhere', ['Mermaid pie diagram']],
  ] as const) {
    test(`keeps the pre that replaces a rendered fence when the page ${where}`, async ({ page }) => {
      await page.goto('tests/fixtures/drop-in.html');
      await expect(host(page, 'fence').locator('svg title')).toHaveText('Mermaid pie diagram');
      const hosts = page.locator('[data-emd-state]');
      const count = await hosts.count();
      await page.evaluate((keeps) => {
        const fence = document.getElementById('fence');
        const plain = document.createElement('pre');
        plain.id = 'plain';
        const code = plain.appendChild(document.createElement('code'));
        code.className = 'language-js';
        code.textContent = 'console.log("plain");';
        fence?.replaceWith(plain);
        if (keeps && fence !== null) {
          document.querySelector('main')?.append(fence);
        }
      }, fences.length > 0);
      await expect(hosts).toHaveCount(count - 1 + fences.length);
      await expect(page.locator('main > #plain')).toHaveText('console.log("plain");');
      await expect(page.locator('#plain')).toBeVisible();
      await expect(host(page, 'fence').locator('svg title')).toHaveText(fences);
    });
  }

  test('follows a fence that the page turns into another language and back in place', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await expect(host(page, 'fence').locator('svg title')).toHaveText('Mermaid pie diagram');
    const hosts = page.locator('[data-emd-state]');
    const count = await hosts.count();
    const recode = (language: string, source: string) =>
      page.evaluate(
        ([name, text]) => {
          const code = document.querySelector('#fence > code');
          if (code !== null) {
            code.className = `language-${name}`;
            code.textContent = text;
          }
        },
        [language, source] as const,
      );
    await recode('js', 'console.log("plain");');
    await expect(hosts).toHaveCount(count - 1);
    await expect(page.locator('main > #fence > code')).toHaveText('console.log("plain");');
    await expect(page.locator('#fence')).toBeVisible();
    await recode('mermaid', 'sequenceDiagram\n  Old->>New: back\n');
    await expect(host(page, 'fence').locator('svg title')).toHaveText('Mermaid sequence diagram');
    await expect(hosts).toHaveCount(count);
  });

  test('shows a block that the page stops marking as Mermaid in place', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    const block = page.locator('#div-block');
    await expect(host(page, 'div-block').locator('svg title')).toHaveText('Mermaid sequence diagram');
    const hosts = page.locator('[data-emd-state]');
    const count = await hosts.count();
    await expect(block).toBeHidden();
    await block.evaluate((element) => element.setAttribute('class', 'note'));
    await expect(hosts).toHaveCount(count - 1);
    await expect(block).toBeVisible();
    await expect(block).not.toHaveAttribute('style');
    await block.evaluate((element) => element.setAttribute('class', 'mermaid'));
    await expect(host(page, 'div-block').locator('svg title')).toHaveText('Mermaid sequence diagram');
    await expect(hosts).toHaveCount(count);
    await expect(block).toBeHidden();
  });

  test('gives a block that stops matching back its own inline display', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await page.evaluate(() => {
      const styled = document.createElement('div');
      styled.className = 'mermaid';
      styled.id = 'styled';
      styled.setAttribute('style', 'display: inline-block; color: rgb(1, 2, 3)');
      styled.textContent = 'flowchart LR\n  Styled --> Block\n';
      document.querySelector('main')?.append(styled);
    });
    const styled = page.locator('#styled');
    await expect(host(page, 'styled').locator('svg')).toContainText('Styled');
    await expect(styled).toBeHidden();
    await styled.evaluate((element) => element.setAttribute('class', 'note'));
    await expect(styled).toBeVisible();
    await expect(styled).toHaveCSS('display', 'inline-block');
    await expect(styled).toHaveCSS('color', 'rgb(1, 2, 3)');
  });

  test('renders a block that the page moves into a new element', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await expect(host(page, 'pre-block').locator('svg title')).toHaveText('Mermaid flowchart diagram');
    const hosts = page.locator('[data-emd-state]');
    const count = await hosts.count();
    await page.evaluate(() => {
      const element = document.getElementById('pre-block');
      if (element === null) {
        return;
      }
      const frame = document.createElement('div');
      frame.id = 'frame';
      element.replaceWith(frame);
      frame.append(element);
    });
    await expect(page.locator('#frame > #pre-block + [data-emd-state]')).toHaveCount(1);
    await expect(hosts).toHaveCount(count);
    await page.evaluate(() => {
      const element = document.getElementById('pre-block');
      if (element !== null) {
        element.textContent = 'flowchart LR\n  Deeper --> Still\n';
      }
    });
    await expect(host(page, 'pre-block').locator('svg')).toContainText('Still');
  });

  test('follows the light or dark colour scheme unless a theme is set', async ({ page }) => {
    await page.emulateMedia({ colorScheme: 'light' });
    await page.goto('tests/fixtures/drop-in.html');
    const auto = host(page, 'pre-block');
    await expect(auto).toHaveAttribute('data-emd-state', 'rendered');
    expect(await svgStyle(auto)).toContain('.emd-bg{fill:#fcfcfd}');
    await page.emulateMedia({ colorScheme: 'dark' });
    await expect.poll(() => svgStyle(auto)).toContain('.emd-bg{fill:#111113}');
    expect(await svgStyle(host(page, 'themed'))).toContain('.emd-bg{fill:#0d1117}');
    const nord = /\.emd-bg\{fill:#[0-9a-f]+\}/.exec(
      cli(['render', '-e', 'svg', '-t', 'nord'], 'flowchart LR\n  A --> B\n'),
    );
    expect(nord?.[0]).toMatch(/^\.emd-bg/);
    await page.evaluate(() => document.querySelector('script[src$="auto.js"]')?.setAttribute('data-emd-theme', 'nord'));
    await expect.poll(() => svgStyle(auto)).toContain(nord?.[0] ?? '');
    expect(await svgStyle(host(page, 'themed'))).toContain('.emd-bg{fill:#0d1117}');
  });

  test('loads from another origin and reads options from its script tag', async ({ page }) => {
    await page.goto('tests/fixtures/cross-origin.html');
    const block = host(page, 'pre-block');
    await expect(block).toHaveAttribute('data-emd-state', 'rendered');
    expect(await svgStyle(block)).toContain('.emd-bg{fill:#0d1117}');
  });

  for (const { selector, html, leave, enter } of SELECTOR_CASES) {
    test(`settles with the selector ${selector} and follows the page in and out of a match`, async ({ page }) => {
      await page.goto('tests/fixtures/selector.html');
      await page.evaluate(
        ([body, chosen]) => {
          document.body.innerHTML = body;
          const tag = document.createElement('script');
          tag.type = 'module';
          tag.src = '../../dist/auto.js';
          tag.setAttribute('data-emd-selector', chosen);
          document.head.append(tag);
        },
        [html, selector] as const,
      );
      const hosts = page.locator('[data-emd-state]');
      await expect(host(page, 'block').locator('svg title')).toHaveText('Mermaid flowchart diagram');
      await expect(page.locator('#block')).toBeHidden();
      expect(await churn(page)).toBe(0);
      await page.evaluate(() => document.querySelector('main')?.classList.add('touched'));
      expect(await churn(page)).toBe(0);
      await expect(hosts).toHaveCount(1);
      await page.evaluate(leave);
      await expect(hosts).toHaveCount(0);
      await expect(page.locator('#block')).toBeVisible();
      expect(await churn(page)).toBe(0);
      await page.evaluate(enter);
      await expect(host(page, 'block').locator('svg title')).toHaveText('Mermaid flowchart diagram');
      await expect(hosts).toHaveCount(1);
      await expect(page.locator('#block')).toBeHidden();
      expect(await churn(page)).toBe(0);
    });
  }

  test('renders and hides a block below a shadow root that run() searches', async ({ page }) => {
    await page.goto('tests/fixtures/drop-in.html');
    await expect(host(page, 'div-block')).toHaveAttribute('data-emd-state', 'rendered');
    await page.evaluate(async () => {
      const outside = document.createElement('section');
      document.querySelector('main')?.append(outside);
      const root = outside.attachShadow({ mode: 'open' });
      root.innerHTML = '<pre class="mermaid" id="shadowed">flowchart LR\n  Inside --&gt; Shadow\n</pre>';
      const url = '/dist/auto.js';
      const auto: { run: (root: ParentNode) => void } = await import(url);
      auto.run(root);
    });
    await expect(host(page, 'shadowed').locator('svg')).toContainText('Shadow');
    await expect(page.locator('#shadowed')).toBeHidden();
  });

  test('renders on the main thread when the script tag asks for it', async ({ page }) => {
    let workers = 0;
    page.on('worker', () => {
      workers += 1;
    });
    await page.goto('tests/fixtures/main-thread.html');
    await expect(host(page, 'div-block')).toHaveAttribute('data-emd-state', 'rendered');
    await expect(host(page, 'div-block').locator('svg')).toHaveCount(1);
    expect(workers).toBe(0);
  });

  test('shows an inline message when the engine cannot load', async ({ page }) => {
    await page.context().route('**/elegant_mermaid_wasm_bg.wasm', (route) => route.abort());
    await page.goto('tests/fixtures/drop-in.html');
    const block = host(page, 'pre-block');
    await expect(block).toHaveAttribute('data-emd-state', 'error');
    await expect(block.getByRole('region')).toHaveAccessibleName(
      /^elegant-mermaid could not load its WebAssembly engine: /,
    );
  });
});
