import type { EditorView } from '@codemirror/view';
import type { EditorFix, EditorRange } from '../diagnostics';

function apply(view: EditorView, fix: EditorFix): string {
  const changes = fix.edits
    .map((edit) => ({ from: edit.from, to: edit.to, insert: edit.newText }))
    .sort((a, b) => a.from - b.from || a.to - b.to);
  view.dispatch({ changes, scrollIntoView: true });
  view.focus();
  return fix.title;
}

export function applyRangeFix(
  view: EditorView,
  ranges: readonly EditorRange[],
  rangeIndex: number,
  fixIndex: number,
): string | null {
  const fix = ranges[rangeIndex]?.fixes[fixIndex];
  return fix === undefined ? null : apply(view, fix);
}

export function applySelectedFix(view: EditorView, ranges: readonly EditorRange[]): string | null {
  const head = view.state.selection.main.head;
  const range = ranges.find(
    (candidate) => candidate.from <= head && head <= candidate.to && candidate.fixes.length > 0,
  );
  const fix = range?.fixes[0];
  return fix === undefined ? null : apply(view, fix);
}
