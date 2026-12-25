import { describe, expect, it } from 'vitest';
import {
  BLACK,
  compositeOver,
  contrastRatio,
  measureCompositedContrast,
  parseCssColor,
  WHITE,
} from './contrast';

describe('parseCssColor', () => {
  it('parses hex, rgb, rgba, space-slash rgb, srgb color(), and transparent', () => {
    expect(parseCssColor('transparent')).toEqual([0, 0, 0, 0]);
    expect(parseCssColor('#fff')).toEqual([255, 255, 255, 1]);
    expect(parseCssColor('#00000080')[3]).toBeCloseTo(128 / 255, 4);
    expect(parseCssColor('rgb(28, 32, 36)')).toEqual([28, 32, 36, 1]);
    expect(parseCssColor('rgba(0, 0, 0, 0.4)')).toEqual([0, 0, 0, 0.4]);
    expect(parseCssColor('rgb(0 0 0 / 40%)')).toEqual([0, 0, 0, 0.4]);
    expect(parseCssColor('color(srgb 0 0 0 / 0.4)')).toEqual([0, 0, 0, 0.4]);
  });

  it('rejects unsupported or malformed CSS color syntax instead of treating it as transparent', () => {
    expect(() => parseCssColor('oklch(0.6 0.15 250)')).toThrow('Unsupported CSS color syntax');
    expect(() => parseCssColor('var(--emd-fg)')).toThrow('Unsupported CSS color syntax');
    expect(() => parseCssColor('not-a-color')).toThrow('Unsupported CSS color syntax');
  });
});

describe('measureCompositedContrast', () => {
  it('passes opaque black over white and rejects 40% black over white after alpha compositing', () => {
    const opaque = measureCompositedContrast({
      color: 'rgb(0, 0, 0)',
      opacity: 1,
      backgrounds: [{ color: '#ffffff' }],
    });
    expect(opaque).toBeCloseTo(21, 1);
    expect(opaque).toBeGreaterThanOrEqual(4.5);

    const translucent = measureCompositedContrast({
      color: 'rgb(0, 0, 0)',
      opacity: 0.4,
      backgrounds: [{ color: '#ffffff' }],
    });
    const blended = compositeOver([0, 0, 0, 0.4], WHITE);
    expect(blended.slice(0, 3)).toEqual([153, 153, 153]);
    expect(translucent).toBeCloseTo(contrastRatio([153, 153, 153, 1], WHITE), 4);
    expect(translucent).toBeLessThan(3);
  });

  it('composites nested translucent surfaces and nested editor token spans against the canvas', () => {
    const lowContrastNestedToken = measureCompositedContrast({
      color: '#8e9299',
      backgrounds: [{ color: 'rgba(255, 255, 255, 0.5)' }, { color: '#fcfcfd' }],
      canvas: WHITE,
    });
    expect(lowContrastNestedToken).toBeLessThan(4.5);

    const darkSurfaceToken = measureCompositedContrast({
      color: '#edeef0',
      backgrounds: [{ color: '#212225' }],
      canvas: BLACK,
    });
    expect(darkSurfaceToken).toBeGreaterThanOrEqual(4.5);
  });
});
