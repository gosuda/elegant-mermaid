import { describe, expect, it } from 'vitest';
import { radarLegendFit } from './radar';

const plotRight = (50 + 600) * 64;
const markerX = (margin: number) => 350 * 64 + (300 + margin) * 48;

function chart(margin: number, axisX: number) {
  const caption = (id: string, x: number, width: number) => ({
    id,
    text: id,
    lines: [id],
    owner: 'plot',
    x,
    y: 5600,
    w: width,
    h: 1280,
  });
  const marker = markerX(margin);
  return {
    version: 1,
    kind: 'radar',
    profile: 'vector',
    stage: 'layout',
    options: { profile: 'vector', marginRight: margin },
    canvas: { w: 64000, h: 44800 },
    boxes: [{ id: 'plot', role: 'node', parent: '', exclusive: false, x: 3200, y: 3200, w: 38400, h: 38400 }],
    labels: [caption('axis.0', axisX, 512), caption('legend.0', marker + 1024, 2048)],
    routes: [],
  };
}

describe('radar legend clearance', () => {
  it('clears both the plot and the axis with the smallest whole-pixel change', () => {
    for (const current of [0, 50, 111, 200]) {
      const marker = markerX(current);
      for (const axisX of [marker + 64, marker + 1043]) {
        const target = radarLegendFit(JSON.stringify(chart(current, axisX)), 1)?.suggestion ?? null;
        if (target === null) throw new Error('Missing fix for an overlapping marker or name');
        const edge = Math.max(plotRight, axisX + 512) + 512;
        const after = marker + (target - current) * 48;
        expect(after).toBeGreaterThanOrEqual(edge);
        expect(after - 48).toBeLessThan(edge);
        expect(radarLegendFit(JSON.stringify(chart(target, axisX)), 1)).toMatchObject({
          margin: target,
          suggestion: null,
        });
      }
    }
  });

  it('does not offer a source edit for contact without overlap or for hidden labels', () => {
    const marker = markerX(50);
    expect(radarLegendFit(JSON.stringify(chart(50, marker - 512)), 1)).toMatchObject({ margin: 50, suggestion: null });
    const d = chart(50, marker);
    d.labels = d.labels.map((l) => ({ ...l, lines: [], x: 0, y: 0, w: 0, h: 0 }));
    expect(radarLegendFit(JSON.stringify(d), 1)).toBeNull();
  });

  it('distinguishes a painted square without a caption from a hidden legend', () => {
    const d = chart(50, markerX(50));
    d.labels = d.labels.map((l) => (l.id === 'legend.0' ? { ...l, text: '', lines: [], x: 0, y: 0, w: 0, h: 0 } : l));
    const output = JSON.stringify(d);
    expect(radarLegendFit(output, 0)).toBeNull();
    expect(radarLegendFit(output, 1)?.suggestion).toBeGreaterThan(50);
    expect(radarLegendFit(output, 2)).toBeNull();
  });

  it('does not propose a margin the radar renderer would ignore', () => {
    const d = chart(50, markerX(50));
    d.canvas.w = 5_000_000;
    const axis = d.labels.find((label) => label.id === 'axis.0');
    if (!axis) throw new Error('Expected the axis in the test input');
    axis.w = (65_536 - 50) * 48 - 512;
    expect(radarLegendFit(JSON.stringify(d), 1)?.suggestion).toBe(65_536);
    axis.w++;
    expect(radarLegendFit(JSON.stringify(d), 1)).toBeNull();
  });

  it('declines invalid geometry and non-layout responses', () => {
    const d = chart(50, markerX(50));
    for (const invalid of [
      { ...d, kind: 'gantt' },
      { ...d, options: { ...d.options, marginRight: 200 } },
      { ...d, options: { ...d.options, marginTop: 60 } },
      { ...d, stage: 'model' },
      { ...d, labels: [...d.labels, d.labels[0]] },
      { ...d, labels: d.labels.map((l) => ({ ...l, owner: 'unknown' })) },
      { ...d, canvas: { w: 1, h: 1 } },
      { ...d, labels: d.labels.map((label) => (label.id === 'legend.0' ? { ...label, h: 0, lines: [] } : label)) },
    ]) {
      expect(radarLegendFit(JSON.stringify(invalid), 1)).toBeNull();
    }
    expect(radarLegendFit('{"kind":"radar",', 1)).toBeNull();
  });
});
