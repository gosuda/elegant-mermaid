export interface DocumentThemeInfo {
  theme: string | null;
  hasVariables: boolean;
}

export function detectDocumentTheme(source: string): DocumentThemeInfo {
  let docTheme: string | null = null;
  let hasVariables = false;

  const frontmatter = source.match(/^---[ \t]*\r?\n([\s\S]*?)\r?\n---[ \t]*(?:\r?\n|$)/);
  if (frontmatter?.[1] !== undefined) {
    const fm = frontmatter[1];
    const themeMatch = fm.match(/^[ \t]+theme[ \t]*:[ \t]*['"]?([A-Za-z0-9_-]+)['"]?[ \t]*$/m);
    if (themeMatch?.[1] !== undefined) {
      docTheme = themeMatch[1];
    }
    if (/^[ \t]+themeVariables[ \t]*:/m.test(fm)) {
      hasVariables = true;
    }
  }

  for (const initMatch of source.matchAll(/%%\{\s*init\s*:\s*([\s\S]*?)\}%%/g)) {
    const body = initMatch[1] ?? '';
    const themeMatch = body.match(/['"]?theme['"]?\s*:\s*['"]([A-Za-z0-9_-]+)['"]/);
    if (themeMatch?.[1] !== undefined) {
      docTheme = themeMatch[1];
    }
    if (/['"]?themeVariables['"]?\s*:\s*\{/.test(body)) {
      hasVariables = true;
    }
  }

  return { theme: docTheme, hasVariables };
}

export function formatThemeSourceNotice(selectedTheme: string, source: string): string | null {
  const doc = detectDocumentTheme(source);
  if (selectedTheme === '') {
    if (doc.theme !== null && doc.hasVariables) {
      return `Document: ${doc.theme} + themeVariables`;
    }
    if (doc.theme !== null) {
      return `Document: ${doc.theme}`;
    }
    if (doc.hasVariables) {
      return 'Document: base + themeVariables';
    }
    return 'Default: elegant-light';
  }
  if (doc.theme !== null || doc.hasVariables) {
    const detail =
      doc.theme !== null ? (doc.hasVariables ? `${doc.theme} + themeVariables` : doc.theme) : 'themeVariables';
    return `Overrides document (${detail})`;
  }
  return null;
}
