type Size = { w: number; h: number };
type Rect = Size & { x: number; y: number };
type LegendFit = { x: number; y: number; margin: number; suggestion: number | null };

const UNITS = 64;
const MAX_CANVAS_PX = 65_536;
const MARKER = 12 * UNITS;
const MARKER_OFFSET = MARKER + 4 * UNITS;
const ROW = 20 * UNITS;
const CLEARANCE = 8 * UNITS;
const SHIFT_PER_PX = (3 * UNITS) / 4;

function record(value: unknown): value is Record<string, unknown> {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

function coordinate(value: unknown): value is number {
  return typeof value === 'number' && Number.isInteger(value) && value >= 0 && value <= 2147483647;
}

function size(value: unknown): value is Size & Record<string, unknown> {
  return record(value) && coordinate(value.w) && coordinate(value.h);
}

function inside(value: unknown, canvas: Size): value is Rect & Record<string, unknown> {
  return (
    size(value) &&
    coordinate(value.x) &&
    coordinate(value.y) &&
    value.x + value.w <= canvas.w &&
    value.y + value.h <= canvas.h
  );
}

function overlaps(a: Rect, b: Rect): boolean {
  return a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h;
}

function legendOrigin(plot: Rect, options: Record<string, unknown>) {
  const { width = 600, height = 600, marginTop = 50, marginRight = 50 } = options;
  if (!coordinate(width) || !coordinate(height) || !coordinate(marginRight) || !coordinate(marginTop)) return null;
  if (!width || !height || Math.max(width, height, marginRight, marginTop) > MAX_CANVAS_PX) return null;
  const x = plot.x + plot.w / 2 + (width / 2 + marginRight) * SHIFT_PER_PX;
  const y = plot.y + plot.h / 2 - (height / 2 + marginTop) * SHIFT_PER_PX;
  return { x, y, margin: marginRight };
}

function readLabels(labels: unknown[], canvas: Size, origin: { x: number; y: number }) {
  const axes: Rect[] = [];
  const rows: Rect[] = [];
  let axisCount = 0;
  for (const label of labels) {
    if (!inside(label, canvas) || label.owner !== 'plot' || typeof label.text !== 'string') return null;
    const { id, lines } = label;
    if (!Array.isArray(lines) || !lines.every((s) => typeof s === 'string')) return null;
    const visible = label.w > 0 && label.h > 0;
    if (visible !== lines.length > 0) return null;
    if (!visible && (label.x || label.y || label.w || label.h)) return null;
    if (id === 'title' && label === labels[0]) continue;
    if (id === `axis.${axisCount}` && !rows.length) {
      axisCount++;
      if (visible) axes.push(label);
      continue;
    }
    if (id !== `legend.${rows.length}`) return null;
    const y = origin.y + rows.length * ROW;
    if (visible && (label.x !== origin.x + MARKER_OFFSET || label.y !== y)) return null;
    rows.push(label);
  }
  return { axes, rows };
}

function measureLegend(dump: unknown, markerCount: number): LegendFit | null {
  if (
    !record(dump) ||
    dump.version !== 1 ||
    dump.stage !== 'layout' ||
    dump.kind !== 'radar' ||
    dump.profile !== 'vector'
  )
    return null;
  const { boxes, labels, canvas, options } = dump;
  if (!size(canvas) || !Array.isArray(boxes) || !Array.isArray(labels) || !record(options)) return null;
  const [plot] = boxes;
  if (!inside(plot, canvas) || plot.id !== 'plot' || plot.role !== 'node' || plot.parent !== '') return null;
  const origin = legendOrigin(plot, options);
  if (
    !origin ||
    origin.x < 0 ||
    origin.y < 0 ||
    origin.x + MARKER > canvas.w ||
    origin.y + (markerCount - 1) * ROW + MARKER > canvas.h
  )
    return null;
  const captions = readLabels(labels, canvas, origin);
  if (!captions?.axes.length || captions.rows.length !== markerCount) return null;
  const { axes, rows } = captions;
  const { x, y, margin } = origin;
  const conflict = axes.some((axis) => {
    if (axis.x + axis.w <= x) return false;
    return rows.some(
      (row, i) => overlaps(axis, { x, y: y + i * ROW, w: MARKER, h: MARKER }) || (row.w > 0 && overlaps(axis, row)),
    );
  });
  if (!conflict) return { ...origin, suggestion: null };
  const edge = axes.reduce((end, axis) => Math.max(end, axis.x + axis.w), plot.x + plot.w);
  const suggestion = margin + Math.ceil((edge + CLEARANCE - x) / SHIFT_PER_PX);
  return suggestion > margin && suggestion <= MAX_CANVAS_PX ? { ...origin, suggestion } : null;
}

export function radarLegendFit(output: string, markerCount: number): LegendFit | null {
  if (!markerCount || !output.includes('"radar"')) return null;
  try {
    return measureLegend(JSON.parse(output), markerCount);
  } catch (error) {
    if (error instanceof SyntaxError) return null;
    throw error;
  }
}

function markerPosition(marker: Element) {
  if (marker.closest('[hidden], [style], [transform], [display="none"], [visibility="hidden"], [opacity="0"]'))
    return null;
  if (marker.getAttribute('width') !== '12' || marker.getAttribute('height') !== '12') return null;
  const x = marker.getAttribute('x');
  const y = marker.getAttribute('y');
  if (!x || !y) return null;
  return { x: Math.round(Number(x) * UNITS), y: Math.round(Number(y) * UNITS) };
}

export function radarMarkers(svg: string): { x: number; y: number; count: number } | null {
  const xml = new DOMParser().parseFromString(svg, 'image/svg+xml');
  const root = xml.documentElement;
  if (
    root.localName !== 'svg' ||
    root.namespaceURI !== 'http://www.w3.org/2000/svg' ||
    xml.querySelector('parsererror')
  )
    return null;
  const markers = root.querySelectorAll(
    ':scope > g.emd-decor > rect:is([class^="emd-s-series-"], [class^="emd-f-series-"])',
  );
  const first = markers.item(0);
  if (!first) return null;
  const origin = markerPosition(first);
  if (!origin || !coordinate(origin.x) || !coordinate(origin.y)) return null;
  for (let i = 1; i < markers.length; i++) {
    const position = markerPosition(markers.item(i));
    if (position?.x !== origin.x || position.y !== origin.y + i * ROW) return null;
  }
  return { ...origin, count: markers.length };
}
