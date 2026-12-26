import { ENGINE_NAME, type EngineId } from './protocol';
import type { PreviewState, TabId } from './view';

export interface SvgMetadata {
  width: number | null;
  height: number | null;
  title: string;
  description: string;
  hasAuthorTitle: boolean;
  kindFallback: string;
}

export interface ExportSpec {
  action: 'download' | 'copy';
  label: string;
  filename: string;
  mime: string;
}

function decodeXmlEntities(text: string): string {
  return text
    .replaceAll('&lt;', '<')
    .replaceAll('&gt;', '>')
    .replaceAll('&quot;', '"')
    .replaceAll('&apos;', "'")
    .replaceAll('&amp;', '&');
}

function parsePositiveNumber(raw: string | undefined): number | null {
  if (raw === undefined) {
    return null;
  }
  const value = Number(raw);
  return Number.isFinite(value) && value > 0 ? value : null;
}

export function parseSvgMetadata(svg: string, fallbackKind = ''): SvgMetadata {
  const rootMatch = svg.match(/<svg\b([^>]*)>/);
  const attrs = rootMatch?.[1] ?? '';
  let width = parsePositiveNumber(attrs.match(/\bwidth=['"]([^'"]+)['"]/)?.[1]);
  let height = parsePositiveNumber(attrs.match(/\bheight=['"]([^'"]+)['"]/)?.[1]);
  if (width === null || height === null) {
    const vb = attrs.match(/\bviewBox=['"]0\s+0\s+([^\s'"]+)\s+([^\s'"]+)['"]/);
    if (width === null) {
      width = parsePositiveNumber(vb?.[1]);
    }
    if (height === null) {
      height = parsePositiveNumber(vb?.[2]);
    }
  }

  const rawTitle = svg.match(/<title\b[^>]*>([\s\S]*?)<\/title>/)?.[1];
  const rawDesc = svg.match(/<desc\b[^>]*>([\s\S]*?)<\/desc>/)?.[1];
  const decodedTitle = rawTitle !== undefined ? decodeXmlEntities(rawTitle).trim() : '';
  const description = rawDesc !== undefined ? decodeXmlEntities(rawDesc).trim() : '';

  const defaultPattern = /^Mermaid(?:\s+([a-z0-9-]+))?\s+diagram$/i;
  const defaultMatch = decodedTitle.match(defaultPattern);
  const inferredKind = defaultMatch?.[1] ?? fallbackKind;
  const hasAuthorTitle = decodedTitle !== '' && defaultMatch === null;
  const kindFallback = inferredKind !== '' ? `Mermaid ${inferredKind} diagram` : 'Mermaid diagram';
  const title = hasAuthorTitle ? decodedTitle : kindFallback;

  return { width, height, title, description, hasAuthorTitle, kindFallback };
}

export function formatDisplayedScale(
  intrinsicWidth: number | null,
  intrinsicHeight: number | null,
  displayedWidth: number | null,
): string | null {
  if (intrinsicWidth === null || intrinsicHeight === null || intrinsicWidth <= 0) {
    return null;
  }
  const dims = `${Math.round(intrinsicWidth)} × ${Math.round(intrinsicHeight)} px`;
  if (displayedWidth === null || displayedWidth <= 0) {
    return dims;
  }
  const pct = Math.max(1, Math.round((displayedWidth / intrinsicWidth) * 100));
  return `${dims} · ${pct}%`;
}

export function accessibleDiagramAlt(
  engine: EngineId,
  meta: SvgMetadata,
  state: PreviewState,
  revision: number,
  compareMode: boolean,
): string {
  const parts: string[] = [];
  if (compareMode) {
    parts.push(`${ENGINE_NAME[engine]}:`);
  }
  parts.push(meta.title);
  if (meta.description !== '') {
    parts.push(`— ${meta.description}`);
  } else if (!meta.hasAuthorTitle) {
    parts.push('(select Text tab for full structure)');
  }
  if (state === 'updating') {
    parts.push(`[Updating from revision ${revision}]`);
  } else if (state === 'last-valid') {
    parts.push(`[Last valid result, revision ${revision}]`);
  }
  return parts.join(' ');
}

export function exportSpecForTab(tab: TabId, engine: EngineId, compareMode: boolean): ExportSpec {
  const engineName = ENGINE_NAME[engine];
  const suffix = compareMode ? `-${engine}` : '';
  switch (tab) {
    case 'svg':
      return {
        action: 'download',
        label: compareMode ? `Save ${engineName} SVG` : 'Save SVG',
        filename: `diagram${suffix}.svg`,
        mime: 'image/svg+xml;charset=utf-8',
      };
    case 'text':
      return {
        action: 'copy',
        label: compareMode ? `Copy ${engineName} text` : 'Copy text',
        filename: `diagram${suffix}.txt`,
        mime: 'text/plain;charset=utf-8',
      };
    case 'layout':
      return {
        action: 'download',
        label: compareMode ? `Save ${engineName} JSON` : 'Save JSON',
        filename: `layout${suffix}.json`,
        mime: 'application/json;charset=utf-8',
      };
    case 'diagnostics':
      return {
        action: 'download',
        label: compareMode ? `Save ${engineName} JSON` : 'Save JSON',
        filename: `diagnostics${suffix}.json`,
        mime: 'application/json;charset=utf-8',
      };
  }
}
