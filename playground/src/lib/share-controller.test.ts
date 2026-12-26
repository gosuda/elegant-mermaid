import { describe, expect, it } from 'vitest';
import { COPY_OK, COPY_REFUSED } from './defaults';
import type { SharePayload } from './share';
import { createShareController } from './share-controller';

function payload(src: string, theme = 'elegant-light'): SharePayload {
  return {
    src,
    opt: { theme, background: null, charset: 'unicode', max_width: null },
  };
}

describe('createShareController (R9)', () => {
  it('removes manual fallback URL and confirmation immediately when source or options change', async () => {
    let generation = 1;
    let sharedUrl: string | null = null;
    let message = '';

    const controller = createShareController({
      supported: () => true,
      encode: async (p) => `enc-${p.src}`,
      writeClipboard: async () => {
        throw new Error('denied');
      },
      currentGeneration: () => generation,
      onState: (next) => {
        sharedUrl = next.sharedUrl;
        if (next.message !== null) {
          message = next.message;
        }
      },
    });

    await controller.copy({
      generation,
      baseHref: 'https://example.test/playground/',
      payload: payload('A'),
    });
    expect(sharedUrl).toBe('https://example.test/playground/#s=enc-A');
    expect(message).toBe(COPY_REFUSED);

    generation += 1;
    controller.invalidate();
    expect(sharedUrl).toBeNull();
    expect(message).toBe('');
  });

  it('prevents a delayed older compression task from overwriting a newer theme request', async () => {
    let generation = 1;
    let sharedUrl: string | null = null;
    let message = '';
    const written: string[] = [];
    let releaseFirst: () => void = () => {};
    const firstGate = new Promise<void>((resolve) => {
      releaseFirst = resolve;
    });

    const controller = createShareController({
      supported: () => true,
      encode: async (p) => {
        if (p.opt.theme === 'elegant-light') {
          await firstGate;
        }
        return `enc-${p.opt.theme}`;
      },
      writeClipboard: async (url) => {
        written.push(url);
      },
      currentGeneration: () => generation,
      onState: (next) => {
        sharedUrl = next.sharedUrl;
        if (next.message !== null) {
          message = next.message;
        }
      },
    });

    const taskA = controller.copy({
      generation,
      baseHref: 'https://example.test/',
      payload: payload('A', 'elegant-light'),
    });

    generation += 1;
    controller.invalidate();
    const taskB = controller.copy({
      generation,
      baseHref: 'https://example.test/',
      payload: payload('A', 'nord'),
    });

    await taskB;
    releaseFirst();
    await taskA;

    expect(written).toEqual(['https://example.test/#s=enc-nord']);
    expect(sharedUrl).toBeNull();
    expect(message).toBe(COPY_OK);
  });
});
