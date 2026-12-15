import { describe, expect, it } from 'vitest';
import { treemapItems } from './treemap';
import type { EngineView } from './view';

const box = (id: string, role: string, parent: string, x: number, y: number, w: number, h: number) => ({
  id,
  role,
  x,
  y,
  w,
  h,
  parent,
  exclusive: false,
});
const label = (id: string, owner: string, text: string, lines: string[] = [text]) => ({
  id,
  owner,
  text,
  x: 0,
  y: 0,
  w: 640,
  h: 640,
  lines,
});

const dump = () => ({
  version: 1,
  stage: 'layout',
  kind: 'treemap',
  profile: 'vector',
  options: {
    profile: 'vector',
    thoroughness: 3,
    max_width: 0,
    direction: 'TB',
    limits: { max_nodes: 2000, max_edges: 5000, max_text_bytes: 1048576 },
  },
  canvas: { w: 61440, h: 32000 },
  boxes: [
    box('root', 'group', '', 0, 0, 61440, 32000),
    box('n0', 'group', 'root', 0, 0, 30720, 32000),
    box('n1', 'node', 'n0', 3840, 4000, 15360, 16000),
    box('n2', 'node', 'n0', 23040, 4000, 7680, 8000),
    box('n3', 'node', 'n0', 23040, 16000, 0, 0),
    box('n4', 'group', 'root', 30720, 0, 30720, 32000),
    box('n5', 'group', 'n4', 30720, 0, 30720, 16000),
    box('n6', 'node', 'n5', 38400, 0, 15360, 8000),
  ],
  routes: [],
  labels: [
    label('title', 'root', 'Sales'),
    label('n0.name', 'n0', 'Category A'),
    label('n0.value', 'n0', '40'),
    label('n1.name', 'n1', 'A very long item name', ['A very long...']),
    label('n1.value', 'n1', '1,234.5', ['1,234...']),
    label('n2.name', 'n2', 'A very long item name'),
    label('n2.value', 'n2', '5.5'),
    label('n3.name', 'n3', 'Hidden zero', []),
    label('n4.name', 'n4', 'Category B'),
    label('n5.name', 'n5', 'Sub B'),
    label('n6.name', 'n6', 'Deep item'),
    label('n6.value', 'n6', '7'),
  ],
});
function preview(output = JSON.stringify(dump())): EngineView {
  return {
    revision: 1,
    valid: { render_svg: { revision: 1, output: '<svg/>' }, layout: { revision: 1, output } },
    answers: { render_svg: { ok: true, output: '<svg/>' }, layout: { ok: true, output } },
    diagnostics: null,
  };
}

describe('treemapItems', () => {
  it('decodes leaves in source order, excluding groups and the synthetic root', () => {
    const items = treemapItems(preview(), 1);
    expect(items.map((item) => item.id)).toEqual(['n1', 'n2', 'n3', 'n6']);
    expect(items[0]).toEqual({
      id: 'n1',
      name: 'A very long item name',
      value: '1,234.5',
      parents: ['Category A'],
      x: 6.25,
      y: 12.5,
      w: 25,
      h: 50,
    });
    expect(items[3]).toEqual({
      id: 'n6',
      name: 'Deep item',
      value: '7',
      parents: ['Category B', 'Sub B'],
      x: 62.5,
      y: 0,
      w: 25,
      h: 25,
    });
    expect(items[1]?.name).toBe(items[0]?.name);
    expect(items[1]?.id).not.toBe(items[0]?.id);
    const shuffled = JSON.stringify(Object.fromEntries(Object.entries(dump()).reverse()));
    expect(treemapItems(preview(shuffled), 1)).toEqual(items);
  });

  it('keeps a zero-area leaf, reads hidden lines from text, and defaults an omitted value to "0"', () => {
    const zero = treemapItems(preview(), 1).find((item) => item.id === 'n3');
    expect(zero).toEqual({
      id: 'n3',
      name: 'Hidden zero',
      value: '0',
      parents: ['Category A'],
      x: 37.5,
      y: 50,
      w: 0,
      h: 0,
    });
  });

  it('decodes hidden or shortened search names and breadcrumbs exactly once', () => {
    const layout = dump();
    layout.labels = [
      label('title', 'root', 'Net\ufdd0_sales', []),
      label('n0.name', 'n0', 'Sales\ufdd0_US', ['Sal...']),
      label('n1.name', 'n1', 'A\ufdd0_B \ufdd0\ufdd0x', ['A_B...']),
      label('n3.name', 'n3', '\ufdd0*hidden\ufdd0* \ufdd0<br/> #95;', []),
    ];
    const items = treemapItems(preview(JSON.stringify(layout)), 1);
    expect(items.find((item) => item.id === 'n1')).toMatchObject({ name: 'A_B \ufdd0x', parents: ['Sales_US'] });
    expect(items.find((item) => item.id === 'n3')).toMatchObject({
      name: '*hidden* <br/> #95;',
      parents: ['Sales_US'],
    });
  });

  it('waits for a late layout and rejects foreign revisions', () => {
    const pending = preview();
    delete pending.valid.layout;
    delete pending.answers.layout;
    expect(treemapItems(pending, 1)).toEqual([]);
    for (const op of ['layout', 'render_svg'] as const) {
      const view = preview();
      view.valid[op] = { revision: 2, output: view.answers[op]?.output ?? '' };
      expect(treemapItems(view, 1)).toEqual([]);
    }
    expect(treemapItems(preview(), 2)).toEqual([]);
    expect(treemapItems(preview(), 1)).toHaveLength(4);
  });

  it.each(['layout', 'render_svg'] as const)(
    'hides retained data after a failed %s retry of the same revision',
    (op) => {
      const view = preview();
      view.answers[op] = { ok: false, output: '' };
      expect(treemapItems(view, 1)).toEqual([]);
    },
  );

  it('rejects an orphaned amount instead of reporting a false zero', () => {
    const broken = dump();
    broken.labels = broken.labels.map((record) =>
      record.id === 'n1.value' ? { ...record, id: 'n99.value', owner: 'n99' } : record,
    );
    expect(treemapItems(preview(JSON.stringify(broken)), 1)).toEqual([]);
  });

  it('rejects malformed JSON, other layouts, and an unusable canvas', () => {
    const outputs = [
      '{"kind":"treemap",',
      JSON.stringify({ ...dump(), version: 2 }),
      JSON.stringify({ ...dump(), stage: 'model' }),
      JSON.stringify({ ...dump(), kind: 'pie' }),
      JSON.stringify({ ...dump(), profile: 'cell' }),
      JSON.stringify({ ...dump(), canvas: { w: 0, h: 32000 } }),
      JSON.stringify({ ...dump(), boxes: dump().boxes.slice(0, 1) }),
    ];
    for (const output of outputs) expect(treemapItems(preview(output), 1)).toEqual([]);
  });

  it('preserves a leaf whose empty name has no label record', () => {
    const unnamed = dump();
    unnamed.labels = unnamed.labels.filter((record) => record.id !== 'n1.name');
    const items = treemapItems(preview(JSON.stringify(unnamed)), 1);
    expect(items[0]).toMatchObject({ name: 'Unnamed item', value: '1,234.5' });
    expect(items[1]?.name).toBe('A very long item name');
  });

  it('rejects inconsistent records', () => {
    const unknownParent = dump();
    for (const record of unknownParent.boxes) if (record.id === 'n1') record.parent = 'missing';
    const foreign = dump();
    for (const record of foreign.labels) if (record.id === 'n1.name') record.owner = 'n2';
    const duplicate = JSON.stringify({ ...dump(), boxes: [...dump().boxes, ...dump().boxes.slice(2, 3)] });
    for (const output of [JSON.stringify(unknownParent), JSON.stringify(foreign), duplicate]) {
      expect(treemapItems(preview(output), 1)).toEqual([]);
    }
  });
});
