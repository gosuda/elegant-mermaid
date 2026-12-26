import { expect, type Page, test } from '@playwright/test';

const BROKEN_SOURCE = 'flowchart LR\n A[x --> B';

async function openPlayground(page: Page): Promise<void> {
  await page.goto('./');
  await expect(page.locator('#panel-svg [data-engine="rust"]')).toHaveAttribute('data-state', 'ready');
  await page.getByRole('radio', { name: 'Compare' }).check();
  await expect(page.locator('#panel-svg [data-engine="go"]')).toHaveAttribute('data-state', 'ready');
}

async function setSource(page: Page, text: string): Promise<void> {
  await page.locator('.cm-content').click();
  await page.keyboard.press('ControlOrMeta+A');
  await page.keyboard.insertText(text);
}

async function runCompositedAudit(
  page: Page,
  injectProbes = false,
): Promise<{ problems: string[]; checkedText: number; checkedDisabled: number }> {
  return page.evaluate((inject) => {
    type Rgba = [number, number, number, number];

    const parseColor = (raw: string): Rgba => {
      const value = raw.trim().toLowerCase();
      if (value === 'transparent') {
        return [0, 0, 0, 0];
      }
      const rgbMatch = value.match(/^rgba?\(([^)]+)\)$/);
      if (rgbMatch !== null) {
        const body = (rgbMatch[1] ?? '').trim();
        if (body.includes(',')) {
          const parts = body.split(',').map((p) => Number(p.trim()));
          if ((parts.length !== 3 && parts.length !== 4) || parts.some((n) => !Number.isFinite(n))) {
            throw new Error(`Unsupported CSS color syntax: "${raw}"`);
          }
          return [parts[0] ?? 0, parts[1] ?? 0, parts[2] ?? 0, parts[3] ?? 1];
        }
        const [channelsPart, alphaPart, ...extra] = body.split('/');
        if (extra.length > 0 || channelsPart === undefined) {
          throw new Error(`Unsupported CSS color syntax: "${raw}"`);
        }
        const channels = channelsPart.trim().split(/\s+/).map(Number);
        const alpha =
          alphaPart === undefined
            ? 1
            : alphaPart.trim().endsWith('%')
              ? Number(alphaPart.trim().slice(0, -1)) / 100
              : Number(alphaPart.trim());
        if (channels.length !== 3 || channels.some((n) => !Number.isFinite(n)) || !Number.isFinite(alpha)) {
          throw new Error(`Unsupported CSS color syntax: "${raw}"`);
        }
        return [channels[0] ?? 0, channels[1] ?? 0, channels[2] ?? 0, alpha];
      }
      const srgbMatch = value.match(/^color\(srgb\s+([^)]+)\)$/);
      if (srgbMatch !== null) {
        const [channelsPart, alphaPart, ...extra] = (srgbMatch[1] ?? '').trim().split('/');
        if (extra.length > 0 || channelsPart === undefined) {
          throw new Error(`Unsupported CSS color syntax: "${raw}"`);
        }
        const channels = channelsPart
          .trim()
          .split(/\s+/)
          .map((n) => Number(n) * 255);
        const alpha = alphaPart === undefined ? 1 : Number(alphaPart.trim());
        if (channels.length !== 3 || channels.some((n) => !Number.isFinite(n)) || !Number.isFinite(alpha)) {
          throw new Error(`Unsupported CSS color syntax: "${raw}"`);
        }
        return [channels[0] ?? 0, channels[1] ?? 0, channels[2] ?? 0, alpha];
      }
      throw new Error(`Unsupported CSS color syntax: "${raw}"`);
    };

    const over = (top: Rgba, bottom: Rgba): Rgba => {
      const alpha = top[3] + bottom[3] * (1 - top[3]);
      if (alpha === 0) {
        return [0, 0, 0, 0];
      }
      const mix = (a: number, b: number) => (a * top[3] + b * bottom[3] * (1 - top[3])) / alpha;
      return [mix(top[0], bottom[0]), mix(top[1], bottom[1]), mix(top[2], bottom[2]), alpha];
    };

    const ownOpacity = (element: Element): number => {
      const op = Number(getComputedStyle(element).opacity);
      return Number.isFinite(op) ? Math.min(1, Math.max(0, op)) : 1;
    };

    const effectiveOpacity = (element: Element | null): number => {
      let product = 1;
      for (let node = element; node !== null; node = node.parentElement) {
        product *= ownOpacity(node);
      }
      return product;
    };

    const scaleAlpha = (color: Rgba, factor: number): Rgba => [
      color[0],
      color[1],
      color[2],
      Math.min(1, Math.max(0, color[3] * factor)),
    ];

    const background = (element: Element | null): Rgba => {
      const layers: Rgba[] = [];
      for (let node = element; node !== null; node = node.parentElement) {
        const bg = scaleAlpha(parseColor(getComputedStyle(node).backgroundColor), effectiveOpacity(node));
        if (bg[3] > 0) {
          layers.push(bg);
          if (bg[3] === 1) {
            break;
          }
        }
      }
      return layers.reduceRight((below, layer) => over(layer, below), [255, 255, 255, 1] as Rgba);
    };

    const luminance = (color: Rgba): number => {
      const linear = color.slice(0, 3).map((channel) => {
        const srgb = channel / 255;
        return srgb <= 0.04045 ? srgb / 12.92 : ((srgb + 0.055) / 1.055) ** 2.4;
      });
      return 0.2126 * (linear[0] ?? 0) + 0.7152 * (linear[1] ?? 0) + 0.0722 * (linear[2] ?? 0);
    };

    const ratio = (first: Rgba, second: Rgba): number => {
      const l1 = luminance(first);
      const l2 = luminance(second);
      return (Math.max(l1, l2) + 0.05) / (Math.min(l1, l2) + 0.05);
    };

    const isVisible = (element: Element): boolean => {
      if (element.closest('.skip') !== null) {
        return false;
      }
      const box = element.getBoundingClientRect();
      if (box.width <= 0 || box.height <= 0) {
        return false;
      }
      for (let node: Element | null = element; node !== null; node = node.parentElement) {
        const style = getComputedStyle(node);
        if (style.display === 'none' || style.visibility === 'hidden' || Number(style.opacity) === 0) {
          return false;
        }
      }
      return true;
    };

    const isDisabledControl = (element: Element): boolean =>
      element.closest('button:disabled, select:disabled, input:disabled, [aria-disabled="true"]') !== null;

    const describeElement = (element: Element): string =>
      `${element.tagName.toLowerCase()}.${element.className} "${(element.textContent ?? '').trim().slice(0, 30)}"`;

    const problems: string[] = [];
    let checkedText = 0;
    let checkedDisabled = 0;

    if (inject) {
      const probe = document.createElement('p');
      probe.id = 'translucent-contrast-probe';
      probe.textContent = 'Translucent probe';
      probe.style.background = '#ffffff';
      probe.style.color = 'rgba(0, 0, 0, 0.4)';
      probe.style.padding = '4px';
      document.body.append(probe);

      const cmLine = document.querySelector('.cm-line');
      if (cmLine !== null) {
        const nested = document.createElement('span');
        nested.id = 'nested-editor-probe';
        nested.textContent = 'faint-token';
        nested.style.color = 'rgba(128, 128, 128, 0.35)';
        cmLine.append(nested);
      }
    }

    const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
    const seenElements = new Set<Element>();
    for (let current = walker.nextNode(); current !== null; current = walker.nextNode()) {
      if ((current.textContent ?? '').trim() === '') {
        continue;
      }
      const parent = current.parentElement;
      if (parent === null || seenElements.has(parent) || !isVisible(parent)) {
        continue;
      }
      seenElements.add(parent);
      const bg = background(parent);
      const fg = over(scaleAlpha(parseColor(getComputedStyle(parent).color), effectiveOpacity(parent)), bg);
      const measured = ratio(fg, bg);
      if (isDisabledControl(parent)) {
        checkedDisabled += 1;
        continue;
      }
      checkedText += 1;
      if (measured < 4.5) {
        problems.push(`text ${describeElement(parent)} ${measured.toFixed(2)}`);
      }
    }

    const edgeSelector =
      'button:not(:disabled), select:not(:disabled), input[type=text]:not(:disabled), .cm-editor, .scroll, .pane .failure, .pane .stale';
    for (const element of document.querySelectorAll(edgeSelector)) {
      if (!isVisible(element)) {
        continue;
      }
      const style = getComputedStyle(element);
      if (style.borderTopWidth === '0px' || style.borderTopStyle === 'none') {
        continue;
      }
      const rawBorder = scaleAlpha(parseColor(style.borderTopColor), effectiveOpacity(element));
      if (rawBorder[3] === 0) {
        continue;
      }
      const parentBg = background(element.parentElement);
      const measured = ratio(over(rawBorder, parentBg), parentBg);
      if (measured < 3) {
        problems.push(`edge ${describeElement(element)} ${measured.toFixed(2)}`);
      }
    }

    const activeElement = document.activeElement;
    if (activeElement !== null && activeElement !== document.body && isVisible(activeElement)) {
      const focusTarget = activeElement.classList.contains('cm-content')
        ? (activeElement.closest('.cm-editor') ?? activeElement)
        : activeElement;
      const focusStyle = getComputedStyle(focusTarget);
      if (focusStyle.outlineStyle !== 'none' && focusStyle.outlineWidth !== '0px') {
        const outlineBg = background(focusTarget.parentElement);
        const outlineColor = over(
          scaleAlpha(parseColor(focusStyle.outlineColor), effectiveOpacity(focusTarget)),
          outlineBg,
        );
        const measured = ratio(outlineColor, outlineBg);
        if (measured < 3) {
          problems.push(`focus ${describeElement(focusTarget)} ${measured.toFixed(2)}`);
        }
      }
    }

    return { problems, checkedText, checkedDisabled };
  }, injectProbes);
}

test.describe('composited contrast', () => {
  for (const scheme of ['light', 'dark'] as const) {
    test(`meets composited text, nested editor, focus, and stale-banner contrast in ${scheme} mode and rejects translucent probes`, async ({
      page,
    }) => {
      await page.emulateMedia({ colorScheme: scheme });
      await openPlayground(page);
      await setSource(page, BROKEN_SOURCE);
      await expect(page.getByText('Last valid result')).toHaveCount(2);

      await page.getByRole('button', { name: 'Copy link' }).focus();
      const clean = await runCompositedAudit(page);
      expect(clean.problems).toEqual([]);
      expect(clean.checkedText).toBeGreaterThan(10);
      expect(clean.checkedDisabled).toBeGreaterThanOrEqual(1);

      const injected = await runCompositedAudit(page, true);
      expect(injected.problems.some((item) => item.includes('Translucent probe'))).toBe(true);
      expect(injected.problems.some((item) => item.includes('faint-token'))).toBe(true);
    });
  }
});
