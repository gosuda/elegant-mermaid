import { describe, expect, it } from 'vitest';
import { formatGalleryLocation, parseGalleryLocation } from './state';

const SLUGS = new Set(['ci-pipeline', 'korean-timeline', 'text-only']);

describe('gallery location state', () => {
  it('formats and parses card anchor links and view modes separately from #s= fragments', () => {
    const url = formatGalleryLocation('/gallery', 'ci-pipeline', 'versus');
    expect(url).toBe('/gallery?view=versus#title-ci-pipeline');
    expect(parseGalleryLocation('?view=versus', '#title-ci-pipeline', SLUGS, () => true)).toEqual({
      slug: 'ci-pipeline',
      mode: 'versus',
    });
  });

  it('omits the query parameter on default svg view and reloads cleanly without session history', () => {
    const url = formatGalleryLocation('/elegant-mermaid/gallery', 'korean-timeline', 'svg');
    expect(url).toBe('/elegant-mermaid/gallery#title-korean-timeline');
    expect(parseGalleryLocation('', '#title-korean-timeline', SLUGS, () => true)).toEqual({
      slug: 'korean-timeline',
      mode: 'svg',
    });
  });

  it('falls back gracefully on unknown IDs or unsupported versus mode', () => {
    expect(parseGalleryLocation('?view=versus', '#title-unknown-card', SLUGS, () => true)).toEqual({
      slug: null,
      mode: 'svg',
    });
    expect(parseGalleryLocation('?view=versus', '#title-text-only', SLUGS, (slug) => slug !== 'text-only')).toEqual({
      slug: 'text-only',
      mode: 'svg',
    });
  });
});
