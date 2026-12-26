import { describe, expect, it } from 'vitest';
import { accessibleDiagramAlt, exportSpecForTab, formatDisplayedScale, parseSvgMetadata } from './svg-meta';

describe('parseSvgMetadata and formatDisplayedScale', () => {
  it('extracts intrinsic dimensions and authored title/description', () => {
    const svg =
      "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 730 128' width='730' height='128'><title id='title'>CI &amp; CD</title><desc id='desc'>Build &lt; Deploy</desc></svg>";
    const meta = parseSvgMetadata(svg, 'flowchart');
    expect(meta).toEqual({
      width: 730,
      height: 128,
      title: 'CI & CD',
      description: 'Build < Deploy',
      hasAuthorTitle: true,
      kindFallback: 'Mermaid flowchart diagram',
    });
    expect(formatDisplayedScale(meta.width, meta.height, 730)).toBe('730 × 128 px · 100%');
    expect(formatDisplayedScale(meta.width, meta.height, 351)).toBe('730 × 128 px · 48%');
  });

  it('detects default engine title and guides screen readers to Text when neither title nor desc was authored', () => {
    const svg =
      "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 300 200' width='300' height='200'><title id='title'>Mermaid er diagram</title></svg>";
    const meta = parseSvgMetadata(svg);
    expect(meta.hasAuthorTitle).toBe(false);
    expect(accessibleDiagramAlt('rust', meta, 'current', 1, false)).toBe(
      'Mermaid er diagram (select Text tab for full structure)',
    );
    expect(accessibleDiagramAlt('go', meta, 'last-valid', 3, true)).toBe(
      'Go: Mermaid er diagram (select Text tab for full structure) [Last valid result, revision 3]',
    );
  });
});

describe('exportSpecForTab', () => {
  it('labels the engine in comparison mode and chooses exact output actions', () => {
    expect(exportSpecForTab('svg', 'rust', false)).toEqual({
      action: 'download',
      label: 'Save SVG',
      filename: 'diagram.svg',
      mime: 'image/svg+xml;charset=utf-8',
    });
    expect(exportSpecForTab('svg', 'go', true).label).toBe('Save Go SVG');
    expect(exportSpecForTab('text', 'rust', true).label).toBe('Copy Rust text');
    expect(exportSpecForTab('layout', 'rust', false).label).toBe('Save JSON');
  });
});
