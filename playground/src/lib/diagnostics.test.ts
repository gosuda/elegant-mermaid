import { describe, expect, it } from 'vitest';
import {
  accessibleName,
  ByteIndex,
  type Diagnostic,
  diagnosticsMatch,
  editorRanges,
  emptySourceDiagnostic,
  hasValidSafeFix,
  mergeDiagnostics,
  validSafeFixes,
} from './diagnostics';

function diagnostic(
  code: string,
  start: number,
  end: number,
  message = 'm',
  severity: Diagnostic['severity'] = 'error',
  fixes: Diagnostic['fixes'] = [],
): Diagnostic {
  return {
    code,
    severity,
    message,
    span: { start, end },
    line: 2,
    column: 4,
    end_line: 2,
    end_column: 6,
    related: [],
    help: '',
    fixes,
  };
}

describe('mergeDiagnostics', () => {
  it('merges diagnostics with equal code, span and message', () => {
    const merged = mergeDiagnostics(
      { diagnostics: [diagnostic('a/x', 3, 5)], source: 's' },
      { diagnostics: [diagnostic('a/x', 3, 5)], source: 's' },
    );
    expect(merged.map((item) => item.engine)).toEqual(['Go and Rust']);
    expect(merged[0]?.disagreement).toBeUndefined();
  });

  it('attributes per-engine severities and fix ownership when equal code, span and message disagree', () => {
    const goFix: Diagnostic['fixes'] = [
      { title: 'Replace arrow', safety: 'safe', edits: [{ span: { start: 3, end: 5 }, new_text: '-->' }] },
    ];
    const merged = mergeDiagnostics(
      { diagnostics: [diagnostic('a/x', 3, 5, 'bad arrow', 'warning', goFix)], source: 'A -> B' },
      { diagnostics: [diagnostic('a/x', 3, 5, 'bad arrow', 'error', [])], source: 'A -> B' },
    );
    expect(merged).toHaveLength(1);
    expect(merged[0]?.engine).toBe('Go and Rust');
    expect(merged[0]?.diagnostic.severity).toBe('error');
    expect(merged[0]?.diagnostic.fixes).toEqual(goFix);
    expect(merged[0]?.disagreement).toEqual({
      goSeverity: 'warning',
      rustSeverity: 'error',
      fixOwner: 'Go',
      summary: 'Go: warning (fix) · Rust: error',
    });
    expect(merged[0] && accessibleName(merged[0])).toContain('(Go: warning (fix) · Rust: error)');
  });

  it('keeps diagnostics that differ in any of the three fields apart', () => {
    const merged = mergeDiagnostics(
      { diagnostics: [diagnostic('a/x', 3, 5), diagnostic('a/y', 3, 5), diagnostic('a/z', 3, 5, 'one')], source: 's' },
      { diagnostics: [diagnostic('a/x', 3, 6), diagnostic('a/y', 3, 5), diagnostic('a/z', 3, 5, 'two')], source: 's' },
    );
    expect(merged.map((item) => `${item.diagnostic.code}:${item.engine}`)).toEqual([
      'a/x:Go',
      'a/x:Rust',
      'a/y:Go and Rust',
      'a/z:Go',
      'a/z:Rust',
    ]);
  });

  it('labels a single engine', () => {
    expect(mergeDiagnostics({ diagnostics: [diagnostic('a/x', 0, 1)], source: '' }, null).map((i) => i.engine)).toEqual(
      ['Go'],
    );
    expect(mergeDiagnostics(null, { diagnostics: [diagnostic('a/x', 0, 1)], source: '' }).map((i) => i.engine)).toEqual(
      ['Rust'],
    );
    expect(mergeDiagnostics(null, null)).toEqual([]);
  });

  it('sorts by span start then code', () => {
    const merged = mergeDiagnostics(
      { diagnostics: [diagnostic('b/x', 9, 9), diagnostic('z/x', 1, 2), diagnostic('a/x', 1, 2)], source: '' },
      null,
    );
    expect(merged.map((item) => item.diagnostic.code)).toEqual(['a/x', 'z/x', 'b/x']);
  });
});

describe('accessibleName', () => {
  it('follows ENGINE SEVERITY CODE, line L, column C: MESSAGE', () => {
    const [item] = mergeDiagnostics(
      {
        diagnostics: [diagnostic('flowchart/unclosed-node-bracket', 3, 5, 'unclosed node bracket', 'warning')],
        source: '',
      },
      null,
    );
    expect(item && accessibleName(item)).toBe(
      'Go warning flowchart/unclosed-node-bracket, line 2, column 4: unclosed node bracket',
    );
  });
});

describe('emptySourceDiagnostic', () => {
  it('matches the registry row for an empty source', () => {
    const value = emptySourceDiagnostic();
    expect(value.code).toBe('common/empty-source');
    expect(value.message).toBe('source is empty');
    expect(value.span).toEqual({ start: 0, end: 0 });
  });
});

describe('ByteIndex', () => {
  it('maps UTF-8 byte offsets to UTF-16 offsets', () => {
    const text = 'aé世🌍z';
    const index = new ByteIndex(text);
    expect(index.utf16(0)).toBe(0);
    expect(index.utf16(1)).toBe(1);
    expect(index.utf16(3)).toBe(2);
    expect(index.utf16(6)).toBe(3);
    expect(index.utf16(10)).toBe(5);
    expect(index.utf16(11)).toBe(6);
  });

  it('maps an offset inside a sequence to the start of that sequence and clamps', () => {
    const index = new ByteIndex('é世');
    expect(index.utf16(1)).toBe(0);
    expect(index.utf16(4)).toBe(1);
    expect(index.utf16(-3)).toBe(0);
    expect(index.utf16(999)).toBe(2);
  });

  it('counts a lone surrogate as three bytes', () => {
    const text = `a${String.fromCharCode(0xd800)}b`;
    const index = new ByteIndex(text);
    expect(index.utf16(4)).toBe(2);
  });

  it('validates exact UTF-8 codepoint boundaries including emoji, combining marks, and CRLF', () => {
    const emoji = new ByteIndex('A😀B');
    expect(emoji.isValidSpan(1, 5)).toBe(true);
    expect(emoji.isValidSpan(2, 5)).toBe(false);
    expect(emoji.isValidSpan(1, 4)).toBe(false);
    expect(emoji.isValidSpan(5, 1)).toBe(false);
    expect(emoji.isValidSpan(0, 7)).toBe(false);
    expect(emoji.isValidSpan(6, 6)).toBe(true);

    const combining = new ByteIndex('e\u0301\r\nx');
    expect(combining.isValidSpan(0, 1)).toBe(true);
    expect(combining.isValidSpan(1, 3)).toBe(true);
    expect(combining.isValidSpan(1, 2)).toBe(false);
    expect(combining.isValidSpan(3, 5)).toBe(true);
  });
});

describe('editorRanges', () => {
  it('converts byte spans and clamps to the document', () => {
    const merged = mergeDiagnostics(
      { diagnostics: [diagnostic('a/x', 3, 6), diagnostic('a/y', 100, 200)], source: 'aé世z' },
      null,
    );
    const ranges = editorRanges(merged, 4);
    expect(ranges.map((range) => [range.from, range.to])).toEqual([
      [2, 3],
      [4, 4],
    ]);
    expect(ranges[0]?.message).toBe('a/x: m');
  });

  it('maps safe fix byte edits and keeps unsafe fixes as suggestions only', () => {
    const fixes: Diagnostic['fixes'] = [
      {
        title: 'Replace the arrow',
        safety: 'safe',
        edits: [{ span: { start: 3, end: 6 }, new_text: '-->' }],
      },
      {
        title: 'Unsafe rewrite',
        safety: 'unsafe',
        edits: [{ span: { start: 0, end: 1 }, new_text: 'x' }],
      },
    ];
    const [range] = editorRanges(
      mergeDiagnostics({ diagnostics: [diagnostic('a/x', 3, 6, 'bad', 'error', fixes)], source: 'aé世z' }, null),
      4,
    );
    expect(range?.fixes).toEqual([{ title: 'Replace the arrow', edits: [{ from: 2, to: 3, newText: '-->' }] }]);
    expect(range?.unsafeSuggestions).toEqual(['Unsafe rewrite']);
  });

  it('rejects mid-codepoint, reversed, overlapping, and out-of-bounds edit spans while keeping adjacent and EOF edits', () => {
    const index = new ByteIndex('A😀B');
    const fixes: Diagnostic['fixes'] = [
      {
        title: 'Mid-emoji span',
        safety: 'safe',
        edits: [{ span: { start: 2, end: 5 }, new_text: 'X' }],
      },
      {
        title: 'Reversed span',
        safety: 'safe',
        edits: [{ span: { start: 5, end: 1 }, new_text: 'X' }],
      },
      {
        title: 'Out-of-bounds span',
        safety: 'safe',
        edits: [{ span: { start: 0, end: 7 }, new_text: 'X' }],
      },
      {
        title: 'Overlapping edits',
        safety: 'safe',
        edits: [
          { span: { start: 0, end: 5 }, new_text: 'X' },
          { span: { start: 1, end: 6 }, new_text: 'Y' },
        ],
      },
      {
        title: 'Adjacent and EOF edits',
        safety: 'safe',
        edits: [
          { span: { start: 0, end: 1 }, new_text: 'a' },
          { span: { start: 1, end: 5 }, new_text: '-' },
          { span: { start: 6, end: 6 }, new_text: '\n' },
        ],
      },
    ];
    const valid = validSafeFixes(fixes, index);
    expect(valid).toEqual([
      {
        title: 'Adjacent and EOF edits',
        edits: [
          { from: 0, to: 1, newText: 'a' },
          { from: 1, to: 3, newText: '-' },
          { from: 4, to: 4, newText: '\n' },
        ],
      },
    ]);

    const onlyInvalid = mergeDiagnostics(
      { diagnostics: [diagnostic('a/x', 0, 1, 'bad', 'error', fixes.slice(0, 4))], source: 'A😀B' },
      null,
    );
    expect(hasValidSafeFix(onlyInvalid, 'A😀B')).toBe(false);
    const withValid = mergeDiagnostics(
      { diagnostics: [diagnostic('a/x', 0, 1, 'bad', 'error', fixes)], source: 'A😀B' },
      null,
    );
    expect(hasValidSafeFix(withValid, 'A😀B')).toBe(true);
    expect(hasValidSafeFix(withValid, 'stale')).toBe(false);
  });
});

describe('diagnosticsMatch', () => {
  it('requires every diagnostic detail to match, not only positions and messages', () => {
    const go = { diagnostics: [diagnostic('a/x', 3, 5)], source: 'same' };
    expect(diagnosticsMatch(go, { diagnostics: [diagnostic('a/x', 3, 5)], source: 'same' })).toBe(true);
    expect(diagnosticsMatch(go, { diagnostics: [diagnostic('a/x', 3, 5, 'm', 'warning')], source: 'same' })).toBe(
      false,
    );
    expect(diagnosticsMatch(go, null)).toBe(false);
  });
});
