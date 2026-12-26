import { ENGINE_NAME } from './protocol';

export interface LineDifference {
  line: number;
  left: string | null;
  right: string | null;
}

export interface BoundedExcerpt {
  preview: string;
  raw: string;
  truncated: boolean;
}

export interface LayoutDifference {
  lineDifference: LineDifference;
  objectDetail: string | null;
}

export interface EngineAnswers {
  failed: boolean;
  layout: { ok: boolean; output: string } | null;
  text: { ok: boolean; output: string } | null;
  svg?: { ok: boolean; output: string } | null;
}

export interface Difference {
  subject: 'Layout' | 'Text';
  difference: LineDifference;
  detail?: string | null;
}

export type SvgComparisonStatus = 'identical' | 'differs' | 'unchecked';

export type Comparison =
  | { kind: 'none'; text: '' }
  | { kind: 'pending' | 'unavailable'; text: string }
  | {
      kind: 'settled';
      text: string;
      difference: Difference | null;
      layoutDifference: LayoutDifference | null;
      textDifference: LineDifference | null;
      svgStatus: SvgComparisonStatus;
    };

export function firstDifference(left: string, right: string): LineDifference | null {
  if (left === right) {
    return null;
  }
  const a = left.split('\n');
  const b = right.split('\n');
  const length = Math.max(a.length, b.length);
  for (let index = 0; index < length; index += 1) {
    const x = index < a.length ? (a[index] ?? '') : null;
    const y = index < b.length ? (b[index] ?? '') : null;
    if (x !== y) {
      return { line: index + 1, left: x, right: y };
    }
  }
  return null;
}

export function excerpt(text: string | null, line: number): string {
  return text === null ? `(no line ${line})` : text;
}

export function boundedExcerpt(text: string | null, line: number, maxChars = 120): BoundedExcerpt {
  if (text === null) {
    const missing = `(no line ${line})`;
    return { preview: missing, raw: missing, truncated: false };
  }
  if (text.length <= maxChars) {
    return { preview: text, raw: text, truncated: false };
  }
  return {
    preview: `${text.slice(0, maxChars)}…`,
    raw: text,
    truncated: true,
  };
}

function formatScalar(value: unknown): string {
  if (value === undefined) {
    return 'absent';
  }
  const encoded = JSON.stringify(value);
  if (encoded === undefined) {
    return String(value);
  }
  return encoded.length > 48 ? `${encoded.slice(0, 45)}…` : encoded;
}

function firstFieldMismatch(left: unknown, right: unknown, path = ''): string | null {
  if (Object.is(left, right)) {
    return null;
  }
  if (Array.isArray(left) && Array.isArray(right)) {
    const limit = Math.max(left.length, right.length);
    for (let i = 0; i < limit; i += 1) {
      const childPath = `${path}[${i}]`;
      if (i >= left.length || i >= right.length) {
        return `${childPath} (${formatScalar(left[i])} vs ${formatScalar(right[i])})`;
      }
      const nested = firstFieldMismatch(left[i], right[i], childPath);
      if (nested !== null) {
        return nested;
      }
    }
    return null;
  }
  if (
    typeof left === 'object' &&
    left !== null &&
    !Array.isArray(left) &&
    typeof right === 'object' &&
    right !== null &&
    !Array.isArray(right)
  ) {
    const leftRec = left as Record<string, unknown>;
    const rightRec = right as Record<string, unknown>;
    const keys = Array.from(new Set([...Object.keys(leftRec), ...Object.keys(rightRec)]));
    for (const key of keys) {
      if (key === 'id' && path === '') {
        continue;
      }
      const childPath = path === '' ? key : `${path}.${key}`;
      const nested = firstFieldMismatch(leftRec[key], rightRec[key], childPath);
      if (nested !== null) {
        return nested;
      }
    }
    return null;
  }
  const label = path === '' ? 'value' : path;
  return `${label} (${formatScalar(left)} vs ${formatScalar(right)})`;
}

function compareIdentifiedList(singular: string, leftItems: unknown, rightItems: unknown): string | null {
  if (!Array.isArray(leftItems) || !Array.isArray(rightItems)) {
    return firstFieldMismatch(leftItems, rightItems, `${singular}s`);
  }
  const limit = Math.max(leftItems.length, rightItems.length);
  for (let i = 0; i < limit; i += 1) {
    const a = leftItems[i] as Record<string, unknown> | undefined;
    const b = rightItems[i] as Record<string, unknown> | undefined;
    if (a === undefined && b !== undefined) {
      const id = typeof b.id === 'string' ? b.id : `#${i}`;
      return `${singular} ${JSON.stringify(id)} missing in Go`;
    }
    if (b === undefined && a !== undefined) {
      const id = typeof a.id === 'string' ? a.id : `#${i}`;
      return `${singular} ${JSON.stringify(id)} missing in Rust`;
    }
    if (a !== undefined && b !== undefined) {
      const aId = typeof a.id === 'string' ? a.id : `#${i}`;
      const bId = typeof b.id === 'string' ? b.id : `#${i}`;
      if (aId !== bId) {
        return `${singular}[${i}].id (${JSON.stringify(aId)} vs ${JSON.stringify(bId)})`;
      }
      const field = firstFieldMismatch(a, b);
      if (field !== null) {
        return `${singular} ${JSON.stringify(aId)} field ${field}`;
      }
    }
  }
  return null;
}

export function describeLayoutDifference(leftRaw: string, rightRaw: string): string | null {
  if (leftRaw === rightRaw) {
    return null;
  }
  if (leftRaw.trimEnd() === rightRaw.trimEnd()) {
    const leftEndsLf = leftRaw.endsWith('\n');
    const rightEndsLf = rightRaw.endsWith('\n');
    if (leftEndsLf !== rightEndsLf) {
      return leftEndsLf ? 'final newline present in Go only' : 'final newline present in Rust only';
    }
    return 'trailing whitespace differs';
  }
  let leftObj: unknown;
  let rightObj: unknown;
  try {
    leftObj = JSON.parse(leftRaw);
    rightObj = JSON.parse(rightRaw);
  } catch {
    return null;
  }
  if (
    typeof leftObj !== 'object' ||
    leftObj === null ||
    Array.isArray(leftObj) ||
    typeof rightObj !== 'object' ||
    rightObj === null ||
    Array.isArray(rightObj)
  ) {
    return null;
  }
  const a = leftObj as Record<string, unknown>;
  const b = rightObj as Record<string, unknown>;
  for (const [key, singular] of [
    ['boxes', 'box'],
    ['routes', 'route'],
    ['labels', 'label'],
  ] as const) {
    if (key in a || key in b) {
      const diff = compareIdentifiedList(singular, a[key], b[key]);
      if (diff !== null) {
        return diff;
      }
    }
  }
  return firstFieldMismatch(a, b);
}

export function compare(go: EngineAnswers, rust: EngineAnswers, revision: number, sourceEmpty: boolean): Comparison {
  if (go.failed && rust.failed) {
    return {
      kind: 'unavailable',
      text: `Comparison unavailable: ${ENGINE_NAME.go} and ${ENGINE_NAME.rust} engines failed`,
    };
  }
  if (go.failed) {
    return { kind: 'unavailable', text: `Comparison unavailable: ${ENGINE_NAME.go} engine failed` };
  }
  if (rust.failed) {
    return { kind: 'unavailable', text: `Comparison unavailable: ${ENGINE_NAME.rust} engine failed` };
  }
  if (sourceEmpty) {
    return { kind: 'unavailable', text: 'Comparison unavailable: current source has errors' };
  }
  const goLayout = go.layout;
  const goText = go.text;
  const rustLayout = rust.layout;
  const rustText = rust.text;
  if (goLayout === null || goText === null) {
    const pending =
      rustLayout === null || rustText === null ? `${ENGINE_NAME.go}, ${ENGINE_NAME.rust}` : ENGINE_NAME.go;
    return {
      kind: 'pending',
      text: `Comparison pending for revision ${revision}: ${pending}`,
    };
  }
  if (rustLayout === null || rustText === null) {
    return { kind: 'pending', text: `Comparison pending for revision ${revision}: ${ENGINE_NAME.rust}` };
  }
  if (!goLayout.ok || !goText.ok || !rustLayout.ok || !rustText.ok) {
    return { kind: 'unavailable', text: 'Comparison unavailable: current source has errors' };
  }
  const layoutLine = firstDifference(goLayout.output, rustLayout.output);
  const textLine = firstDifference(goText.output, rustText.output);
  const layoutDetail = layoutLine !== null ? describeLayoutDifference(goLayout.output, rustLayout.output) : null;
  const layoutDifference: LayoutDifference | null =
    layoutLine !== null ? { lineDifference: layoutLine, objectDetail: layoutDetail } : null;

  let svgStatus: SvgComparisonStatus = 'unchecked';
  if (go.svg?.ok && rust.svg?.ok) {
    svgStatus = go.svg.output === rust.svg.output ? 'identical' : 'differs';
  }

  const summary = `Layout: ${layoutLine === null ? 'identical' : 'differs'} · Text: ${textLine === null ? 'identical' : 'differs'} · SVG: ${svgStatus}`;
  const difference: Difference | null =
    layoutLine !== null
      ? { subject: 'Layout', difference: layoutLine, detail: layoutDetail }
      : textLine !== null
        ? { subject: 'Text', difference: textLine, detail: null }
        : null;
  return {
    kind: 'settled',
    text: summary,
    difference,
    layoutDifference,
    textDifference: textLine,
    svgStatus,
  };
}
