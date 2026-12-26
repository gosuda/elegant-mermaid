import type { EngineDiagnostics } from './diagnostics';
import type { AnswerOp } from './protocol';

export type TabId = 'svg' | 'text' | 'layout' | 'diagnostics';
export type RenderTime = 'idle' | 'pending' | number;
export type PreviewState = 'current' | 'updating' | 'last-valid';

export interface TabSpec {
  id: TabId;
  label: string;
  op: AnswerOp;
}

export const TABS: readonly TabSpec[] = [
  { id: 'svg', label: 'SVG', op: 'render_svg' },
  { id: 'text', label: 'Text', op: 'render_text' },
  { id: 'layout', label: 'Layout', op: 'layout' },
  { id: 'diagnostics', label: 'Diagnostics JSON', op: 'check' },
];

export interface Answer {
  ok: boolean;
  output: string;
}

export interface ValidSlot {
  revision: number;
  output: string;
}

export interface EngineView {
  revision: number;
  answers: Partial<Record<AnswerOp, Answer>>;
  failures?: Partial<Record<AnswerOp, string>>;
  valid: Partial<Record<AnswerOp, ValidSlot>>;
  diagnostics: EngineDiagnostics | null;
}

export interface PaneContent {
  slot: ValidSlot | null;
  state: PreviewState;
  stale: boolean;
  updating: boolean;
  invalid: boolean;
  trouble: string | null;
}

export function emptyView(): EngineView {
  return { revision: 0, answers: {}, failures: {}, valid: {}, diagnostics: null };
}

export function paneContent(view: EngineView, op: AnswerOp, latest: number, currentInput = true): PaneContent {
  const slot = view.valid[op] ?? null;
  const isCurrentRevision = currentInput && view.revision === latest;
  const answer = isCurrentRevision ? view.answers[op] : undefined;
  const trouble = isCurrentRevision ? (view.failures?.[op] ?? null) : null;
  const sourceFailed = op !== 'check' && trouble === null && answer !== undefined && !answer.ok;
  const failed = trouble !== null || sourceFailed;
  const settledCurrent =
    isCurrentRevision &&
    trouble === null &&
    answer !== undefined &&
    (op === 'check' || answer.ok) &&
    slot !== null &&
    slot.revision === latest;

  if (slot !== null) {
    if (settledCurrent) {
      return { slot, state: 'current', stale: false, updating: false, invalid: false, trouble: null };
    }
    if (failed) {
      return { slot, state: 'last-valid', stale: true, updating: false, invalid: false, trouble };
    }
    return { slot, state: 'updating', stale: true, updating: true, invalid: false, trouble: null };
  }

  return {
    slot: null,
    state: 'current',
    stale: false,
    updating: false,
    invalid: sourceFailed,
    trouble,
  };
}

export function nextTab(current: TabId, key: string): TabId | null {
  const index = TABS.findIndex((tab) => tab.id === current);
  const last = TABS.length - 1;
  let target: number;
  switch (key) {
    case 'ArrowRight':
      target = index === last ? 0 : index + 1;
      break;
    case 'ArrowLeft':
      target = index === 0 ? last : index - 1;
      break;
    case 'Home':
      target = 0;
      break;
    case 'End':
      target = last;
      break;
    default:
      return null;
  }
  return TABS[target]?.id ?? null;
}

export function failureText(name: string, message: string): string {
  return `The ${name} engine could not load: ${message.replace(/\.+$/, '')}. Check your connection, then select Retry ${name} engine.`;
}

export function operationFailureText(name: string, label: string, message: string): string {
  return `The ${name} engine could not render ${label}: ${message.replace(/\.+$/, '')}. Select Retry ${name} engine.`;
}

const MIB = 1024 * 1024;

export function mebibytes(bytes: number): string {
  return (bytes / MIB).toFixed(1);
}

export function progressText(loaded: number, total: number | null): string {
  if (total !== null && total > 0 && loaded <= total) {
    return `${mebibytes(loaded)} of ${mebibytes(total)} MiB`;
  }
  return `${mebibytes(loaded)} MiB`;
}
