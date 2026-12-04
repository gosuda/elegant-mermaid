import { resolve } from '$app/paths';
import { GALLERY_EXAMPLES, GALLERY_MEASUREMENTS, MERMAID_COMPARISON } from '../../lib/gallery/examples';
import { encodeShare } from '../../lib/share';
import type { PageServerLoad } from './$types';

export const load: PageServerLoad = async () => {
  const examples = await Promise.all(
    GALLERY_EXAMPLES.map(async (example) => {
      const encoded = await encodeShare({
        src: example.source,
        opt: { theme: 'elegant-light', background: null, charset: 'unicode', max_width: null },
      });
      return { ...example, playgroundHref: `${resolve('/')}#s=${encoded}` };
    }),
  );
  return { examples, measurements: GALLERY_MEASUREMENTS, comparison: MERMAID_COMPARISON };
};
