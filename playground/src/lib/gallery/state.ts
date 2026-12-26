export type GalleryMode = 'svg' | 'versus' | 'text';

export interface GallerySelection {
  slug: string | null;
  mode: GalleryMode;
}

const TITLE_HASH_PREFIX = '#title-';

function isGalleryMode(value: string | null): value is GalleryMode {
  return value === 'svg' || value === 'versus' || value === 'text';
}

export function parseGalleryLocation(
  search: string,
  hash: string,
  validSlugs: ReadonlySet<string>,
  supportsVersus: (slug: string) => boolean,
): GallerySelection {
  let candidateSlug: string | null = null;
  if (hash.startsWith(TITLE_HASH_PREFIX)) {
    try {
      candidateSlug = decodeURIComponent(hash.slice(TITLE_HASH_PREFIX.length));
    } catch {
      candidateSlug = null;
    }
  }
  const params = new URLSearchParams(search);
  if (candidateSlug === null) {
    candidateSlug = params.get('card');
  }
  if (candidateSlug === null || !validSlugs.has(candidateSlug)) {
    return { slug: null, mode: 'svg' };
  }
  const rawView = params.get('view');
  let mode: GalleryMode = isGalleryMode(rawView) ? rawView : 'svg';
  if (mode === 'versus' && !supportsVersus(candidateSlug)) {
    mode = 'svg';
  }
  return { slug: candidateSlug, mode };
}

export function formatGalleryLocation(pathname: string, slug: string, mode: GalleryMode): string {
  const encodedSlug = encodeURIComponent(slug);
  const query = mode === 'svg' ? '' : `?view=${mode}`;
  return `${pathname}${query}#title-${encodedSlug}`;
}
