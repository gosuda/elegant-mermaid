import { ENGINE_NAME } from './protocol';

export interface LineDifference {
  line: number;
  left: string | null;
  right: string | null;
}

export interface EngineAnswers {
  failed: boolean;
  layout: { ok: boolean; output: string } | null;
  text: { ok: boolean; output: string } | null;
}

export interface Difference {
  subject: 'Layout' | 'Text';
  difference: LineDifference;
}

export type Comparison =
  | { kind: 'none'; text: '' }
  | { kind: 'pending' | 'unavailable'; text: string }
  | { kind: 'settled'; text: string; difference: Difference | null };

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
  const layout = firstDifference(goLayout.output, rustLayout.output);
  const text = firstDifference(goText.output, rustText.output);
  const summary = `Layout: ${layout === null ? 'identical' : 'differs'} · Text: ${text === null ? 'identical' : 'differs'}`;
  const difference: Difference | null =
    layout !== null
      ? { subject: 'Layout', difference: layout }
      : text !== null
        ? { subject: 'Text', difference: text }
        : null;
  return { kind: 'settled', text: summary, difference };
}
