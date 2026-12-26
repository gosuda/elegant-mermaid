import { describe, expect, it } from 'vitest';
import { detectDocumentTheme, formatThemeSourceNotice } from './doc-theme';

describe('detectDocumentTheme and formatThemeSourceNotice', () => {
  it('detects frontmatter theme and init themeVariables with init precedence', () => {
    const fmSource = '---\nconfig:\n  theme: dark\n---\nflowchart LR\n  A --> B\n';
    expect(detectDocumentTheme(fmSource)).toEqual({ theme: 'dark', hasVariables: false });
    expect(formatThemeSourceNotice('elegant-light', fmSource)).toBe('Overrides document (dark)');
    expect(formatThemeSourceNotice('', fmSource)).toBe('Document: dark');

    const initOverride = `${fmSource}%%{init: {'theme': 'base', 'themeVariables': {'lineColor': '#cc3311'}}}%%\n`;
    expect(detectDocumentTheme(initOverride)).toEqual({ theme: 'base', hasVariables: true });
    expect(formatThemeSourceNotice('', initOverride)).toBe('Document: base + themeVariables');
    expect(formatThemeSourceNotice('nord', initOverride)).toBe('Overrides document (base + themeVariables)');
  });

  it('returns null when an explicit theme is chosen and the document has no theme configuration', () => {
    const plain = 'flowchart LR\n  A --> B\n';
    expect(formatThemeSourceNotice('elegant-light', plain)).toBeNull();
    expect(formatThemeSourceNotice('', plain)).toBe('Default: elegant-light');
  });
});
