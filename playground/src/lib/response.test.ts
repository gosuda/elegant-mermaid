import { describe, expect, it } from 'vitest';
import { parseFixResponse, parseResponse } from './response';

const VALID_DIAGNOSTIC = {
  code: 'a/b',
  severity: 'error',
  message: 'm',
  span: { start: 0, end: 1 },
  line: 1,
  column: 1,
  end_line: 1,
  end_column: 2,
  related: [],
  help: '',
  fixes: [],
};

describe('parseResponse', () => {
  it('reads the four keys', () => {
    const raw = JSON.stringify({ ok: true, output: 'x', diagnostics: [], applied: 2 });
    expect(parseResponse(raw)).toEqual({ ok: true, output: 'x', diagnostics: [], applied: 2 });
  });

  it('rejects a response containing any malformed diagnostic', () => {
    const mixed = JSON.stringify({
      ok: false,
      output: '',
      diagnostics: [VALID_DIAGNOSTIC, { code: 1 }],
      applied: 0,
    });
    expect(parseResponse(mixed)).toBeNull();
    const valid = JSON.stringify({
      ok: false,
      output: '',
      diagnostics: [VALID_DIAGNOSTIC],
      applied: 0,
    });
    expect(parseResponse(valid)?.diagnostics).toEqual([VALID_DIAGNOSTIC]);
  });

  it('rejects text that is not a response', () => {
    expect(parseResponse('nope')).toBeNull();
    expect(parseResponse('null')).toBeNull();
    expect(parseResponse('{"ok":1}')).toBeNull();
    expect(parseResponse('{"ok":true,"output":"","diagnostics":{}}')).toBeNull();
  });
});

describe('parseFixResponse', () => {
  const input = 'flowchart LR\n  A -> B\n';

  it('accepts valid applied fixes even when diagnostics remain', () => {
    const raw = JSON.stringify({
      ok: true,
      output: 'flowchart LR\n  A --> B\n',
      diagnostics: [VALID_DIAGNOSTIC],
      applied: 1,
    });
    expect(parseFixResponse(raw, input)).toEqual({
      ok: true,
      output: 'flowchart LR\n  A --> B\n',
      diagnostics: [VALID_DIAGNOSTIC],
      applied: 1,
    });
  });

  it('accepts zero applied edits only when the output matches the input', () => {
    const unchanged = JSON.stringify({ ok: true, output: input, diagnostics: [], applied: 0 });
    expect(parseFixResponse(unchanged, input)?.applied).toBe(0);
    const wiped = JSON.stringify({ ok: true, output: '', diagnostics: [], applied: 0 });
    expect(parseFixResponse(wiped, input)).toBeNull();
  });

  it('rejects false ok, missing applied, negative applied, and malformed diagnostics', () => {
    expect(
      parseFixResponse(JSON.stringify({ ok: false, output: input, diagnostics: [], applied: 0 }), input),
    ).toBeNull();
    expect(parseFixResponse(JSON.stringify({ ok: true, output: input, diagnostics: [] }), input)).toBeNull();
    expect(
      parseFixResponse(JSON.stringify({ ok: true, output: input, diagnostics: [], applied: -1 }), input),
    ).toBeNull();
    expect(
      parseFixResponse(JSON.stringify({ ok: true, output: input, diagnostics: [{ code: 'bad' }], applied: 0 }), input),
    ).toBeNull();
  });
});
