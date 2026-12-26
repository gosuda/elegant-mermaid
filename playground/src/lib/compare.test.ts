import { describe, expect, it } from 'vitest';
import {
  boundedExcerpt,
  compare,
  describeLayoutDifference,
  type EngineAnswers,
  excerpt,
  firstDifference,
} from './compare';

const done = (layout: string, text: string, ok = true, svg?: string): EngineAnswers => ({
  failed: false,
  layout: { ok, output: layout },
  text: { ok, output: text },
  ...(svg !== undefined ? { svg: { ok, output: svg } } : {}),
});
const waiting: EngineAnswers = { failed: false, layout: null, text: null };
const failed: EngineAnswers = { failed: true, layout: null, text: null };

describe('firstDifference and boundedExcerpt', () => {
  it('is null for equal text', () => {
    expect(firstDifference('a\nb\n', 'a\nb\n')).toBeNull();
  });

  it('numbers lines from 1', () => {
    expect(firstDifference('a\nb\nc', 'a\nx\nc')).toEqual({ line: 2, left: 'b', right: 'x' });
  });

  it('reports a missing line as null', () => {
    expect(firstDifference('a\nb', 'a')).toEqual({ line: 2, left: 'b', right: null });
    expect(firstDifference('a', 'a\nb')).toEqual({ line: 2, left: null, right: 'b' });
    expect(excerpt(null, 2)).toBe('(no line 2)');
    expect(excerpt('b', 2)).toBe('b');
  });

  it('sees a trailing line feed as a difference', () => {
    expect(firstDifference('a\n', 'a')).toEqual({ line: 2, left: '', right: null });
  });

  it('truncates long lines while retaining raw text', () => {
    const long = 'x'.repeat(150);
    const bounded = boundedExcerpt(long, 1, 40);
    expect(bounded.truncated).toBe(true);
    expect(bounded.preview).toBe(`${'x'.repeat(40)}…`);
    expect(bounded.raw).toBe(long);
  });
});

describe('describeLayoutDifference', () => {
  it('identifies a changed box coordinate by object ID and field', () => {
    const a = JSON.stringify({
      boxes: [
        { id: 'A', rect: { x: 10, y: 20, w: 100, h: 50 } },
        { id: 'B', rect: { x: 200, y: 20, w: 100, h: 50 } },
      ],
      routes: [
        {
          id: 'e0',
          points: [
            { x: 110, y: 45 },
            { x: 200, y: 45 },
          ],
        },
      ],
    });
    const b = JSON.stringify({
      boxes: [
        { id: 'A', rect: { x: 10, y: 20, w: 100, h: 50 } },
        { id: 'B', rect: { x: 204, y: 20, w: 100, h: 50 } },
      ],
      routes: [
        {
          id: 'e0',
          points: [
            { x: 110, y: 45 },
            { x: 200, y: 45 },
          ],
        },
      ],
    });
    expect(describeLayoutDifference(a, b)).toBe('box "B" field rect.x (200 vs 204)');
  });

  it('identifies a changed route point by route ID and point index', () => {
    const a = JSON.stringify({
      boxes: [],
      routes: [
        {
          id: 'e0',
          points: [
            { x: 0, y: 0 },
            { x: 10, y: 20 },
          ],
        },
      ],
    });
    const b = JSON.stringify({
      boxes: [],
      routes: [
        {
          id: 'e0',
          points: [
            { x: 0, y: 0 },
            { x: 10, y: 25 },
          ],
        },
      ],
    });
    expect(describeLayoutDifference(a, b)).toBe('route "e0" field points[1].y (20 vs 25)');
  });

  it('keeps an added final newline visible and falls back to null on malformed JSON', () => {
    expect(describeLayoutDifference('{"boxes":[]}\n', '{"boxes":[]}')).toBe('final newline present in Go only');
    expect(describeLayoutDifference('{"boxes":[]}', '{"boxes":[]}\n')).toBe('final newline present in Rust only');
    expect(describeLayoutDifference('{not-json-1', '{not-json-2')).toBeNull();
  });
});

describe('compare', () => {
  it('labels SVG unchecked unless SVG outputs are supplied', () => {
    const result = compare(done('l', 't'), done('l', 't'), 3, false);
    expect(result).toEqual({
      kind: 'settled',
      text: 'Layout: identical · Text: identical · SVG: unchecked',
      difference: null,
      layoutDifference: null,
      textDifference: null,
      svgStatus: 'unchecked',
    });

    const withSvg = compare(done('l', 't', true, '<svg/>'), done('l', 't', true, '<svg/>'), 3, false);
    expect(withSvg.kind === 'settled' && withSvg.svgStatus).toBe('identical');
    expect(withSvg.text).toBe('Layout: identical · Text: identical · SVG: identical');
  });

  it('exposes Layout and Text differences independently when both differ', () => {
    const result = compare(done('l1\nl2', 't1'), done('l1\nx2', 't2'), 3, false);
    expect(result).toEqual({
      kind: 'settled',
      text: 'Layout: differs · Text: differs · SVG: unchecked',
      difference: { subject: 'Layout', difference: { line: 2, left: 'l2', right: 'x2' }, detail: null },
      layoutDifference: { lineDifference: { line: 2, left: 'l2', right: 'x2' }, objectDetail: null },
      textDifference: { line: 1, left: 't1', right: 't2' },
      svgStatus: 'unchecked',
    });
    const textOnly = compare(done('l', 't1'), done('l', 't2'), 3, false);
    expect(textOnly.kind === 'settled' && textOnly.difference?.subject).toBe('Text');
  });

  it('names the engines that have not answered', () => {
    expect(compare(waiting, done('l', 't'), 4, false).text).toBe('Comparison pending for revision 4: Go');
    expect(compare(done('l', 't'), waiting, 4, false).text).toBe('Comparison pending for revision 4: Rust');
    expect(compare(waiting, waiting, 4, false).text).toBe('Comparison pending for revision 4: Go, Rust');
  });

  it('reports a failed engine before anything else', () => {
    expect(compare(failed, waiting, 4, false).text).toBe('Comparison unavailable: Go engine failed');
    expect(compare(done('l', 't'), failed, 4, false).text).toBe('Comparison unavailable: Rust engine failed');
  });

  it('reports both failed engines instead of hiding the second one', () => {
    const result = compare(failed, failed, 4, false);
    expect(result.kind).toBe('unavailable');
    expect(result.text).toContain('Go');
    expect(result.text).toContain('Rust');
  });

  it('reports a source with errors', () => {
    expect(compare(done('', '', false), done('', '', false), 2, false).text).toBe(
      'Comparison unavailable: current source has errors',
    );
    expect(compare(done('l', 't'), done('', '', false), 2, false).text).toBe(
      'Comparison unavailable: current source has errors',
    );
    expect(compare(waiting, waiting, 2, true).text).toBe('Comparison unavailable: current source has errors');
  });
});
