import type { EngineView } from './view';

type Size = { w: number; h: number };
type Box = Size & { id: string; parent: string; role: 'node' | 'group'; x: number; y: number };
type Group = { name: string; parent: Group | null };

const literalMarkAndScalar = /\ufdd0(.?)/gsu;

export interface TreemapItem extends Size {
  id: string;
  name: string;
  value: string;
  readonly parents: readonly string[];
  x: number;
  y: number;
}

function record(value: unknown): value is Record<string, unknown> {
  return typeof value === 'object' && value !== null;
}

function coordinate(value: unknown): value is number {
  return typeof value === 'number' && Number.isSafeInteger(value) && value >= 0;
}

function size(value: unknown): value is Size & Record<string, unknown> {
  return record(value) && coordinate(value.w) && coordinate(value.h);
}

function box(value: unknown, canvas: Size): value is Box {
  return (
    size(value) &&
    typeof value.id === 'string' &&
    typeof value.parent === 'string' &&
    (value.role === 'node' || value.role === 'group') &&
    coordinate(value.x) &&
    coordinate(value.y) &&
    value.x + value.w <= canvas.w &&
    value.y + value.h <= canvas.h
  );
}

function labelText(labels: readonly unknown[], owners: ReadonlyMap<string, Box>): Map<string, string> | null {
  const text = new Map<string, string>();
  for (const label of labels) {
    if (!record(label) || typeof label.owner !== 'string' || typeof label.text !== 'string') return null;
    const { id, owner } = label;
    if (typeof id !== 'string' || text.has(id) || !owners.has(owner)) return null;
    if (owner === 'root' ? id !== 'title' : id !== `${owner}.name` && id !== `${owner}.value`) return null;
    text.set(id, label.text);
  }
  return text;
}

function ancestry(group: Group | null): string[] {
  const names = [];
  for (let current = group; current; current = current.parent) names.push(current.name);
  return names.reverse();
}

function leaves(boxes: Iterable<Box>, canvas: Size, text: ReadonlyMap<string, string>): TreemapItem[] {
  const groups = new Map<string, Group | null>();
  const items: TreemapItem[] = [];
  for (const tile of boxes) {
    const { id, role } = tile;
    if (id === 'root' && role === 'group' && tile.parent === '') {
      groups.set(id, null);
      continue;
    }
    const parent = groups.get(tile.parent);
    if (parent === undefined) return [];
    const name = text.get(`${id}.name`)?.replace(literalMarkAndScalar, '$1');
    if (role === 'group') {
      groups.set(id, { name: name ?? 'Unnamed group', parent });
      continue;
    }
    items.push({
      id,
      name: name ?? 'Unnamed item',
      value: text.get(`${id}.value`) ?? '0',
      get parents() {
        return ancestry(parent);
      },
      x: (100 * tile.x) / canvas.w,
      y: (100 * tile.y) / canvas.h,
      w: (100 * tile.w) / canvas.w,
      h: (100 * tile.h) / canvas.h,
    });
  }
  return items;
}

function readItems(dump: unknown): TreemapItem[] {
  if (
    !record(dump) ||
    dump.version !== 1 ||
    dump.stage !== 'layout' ||
    dump.kind !== 'treemap' ||
    dump.profile !== 'vector'
  )
    return [];
  const { canvas, labels, boxes } = dump;
  if (!size(canvas) || !canvas.w || !canvas.h || !Array.isArray(labels) || !Array.isArray(boxes)) return [];
  const owners = new Map<string, Box>();
  for (const tile of boxes) {
    if (!box(tile, canvas) || owners.has(tile.id)) return [];
    owners.set(tile.id, tile);
  }
  const text = labelText(labels, owners);
  return text === null ? [] : leaves(owners.values(), canvas, text);
}

export function treemapItems(view: EngineView, latest: number): TreemapItem[] {
  const { layout, render_svg: svg } = view.valid;
  if (view.revision !== latest || !view.answers.render_svg?.ok || !view.answers.layout?.ok) return [];
  if (svg?.revision !== latest || layout?.revision !== latest || !layout.output.includes('"treemap"')) return [];
  try {
    return readItems(JSON.parse(layout.output));
  } catch (error) {
    if (error instanceof SyntaxError) return [];
    throw error;
  }
}
