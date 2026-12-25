import { describe, expect, it } from 'vitest';
import { emptyView, failureText, nextTab, operationFailureText, paneContent, progressText } from './view';

describe('paneContent', () => {
  it('marks the retained preview as updating immediately when a new revision or unissued edit is pending', () => {
    const pendingRevision = { ...emptyView(), revision: 2, valid: { render_svg: { revision: 1, output: '<svg/>' } } };
    expect(paneContent(pendingRevision, 'render_svg', 2)).toEqual({
      slot: { revision: 1, output: '<svg/>' },
      state: 'updating',
      stale: true,
      updating: true,
      invalid: false,
      trouble: null,
    });

    const unissuedEdit = {
      ...emptyView(),
      revision: 1,
      answers: { render_svg: { ok: true, output: '<svg/>' } },
      valid: { render_svg: { revision: 1, output: '<svg/>' } },
    };
    expect(paneContent(unissuedEdit, 'render_svg', 1, false)).toEqual({
      slot: { revision: 1, output: '<svg/>' },
      state: 'updating',
      stale: true,
      updating: true,
      invalid: false,
      trouble: null,
    });
  });

  it('clears the updating state once a matching answer arrives', () => {
    const current = {
      ...emptyView(),
      revision: 2,
      answers: { render_svg: { ok: true, output: '<svg id="v2"/>' } },
      valid: { render_svg: { revision: 2, output: '<svg id="v2"/>' } },
    };
    expect(paneContent(current, 'render_svg', 2)).toEqual({
      slot: { revision: 2, output: '<svg id="v2"/>' },
      state: 'current',
      stale: false,
      updating: false,
      invalid: false,
      trouble: null,
    });
  });

  it('marks the last valid output as last-valid when the newest answer failed', () => {
    const view = {
      ...emptyView(),
      revision: 3,
      answers: { render_svg: { ok: false, output: '' } },
      valid: { render_svg: { revision: 2, output: '<svg/>' } },
    };
    expect(paneContent(view, 'render_svg', 3)).toEqual({
      slot: { revision: 2, output: '<svg/>' },
      state: 'last-valid',
      stale: true,
      updating: false,
      invalid: false,
      trouble: null,
    });
  });

  it('distinguishes engine decoding or transport trouble from diagram syntax errors', () => {
    const withSlot = {
      ...emptyView(),
      revision: 3,
      failures: { layout: 'unreadable response' },
      valid: { layout: { revision: 2, output: '{"canvas":{}}' } },
    };
    expect(paneContent(withSlot, 'layout', 3)).toEqual({
      slot: { revision: 2, output: '{"canvas":{}}' },
      state: 'last-valid',
      stale: true,
      updating: false,
      invalid: false,
      trouble: 'unreadable response',
    });

    const withoutSlot = {
      ...emptyView(),
      revision: 1,
      failures: { layout: 'unreadable response' },
    };
    expect(paneContent(withoutSlot, 'layout', 1)).toEqual({
      slot: null,
      state: 'current',
      stale: false,
      updating: false,
      invalid: false,
      trouble: 'unreadable response',
    });
  });

  it('reports an invalid state when no valid output exists and the source has errors', () => {
    const view = { ...emptyView(), revision: 1, answers: { layout: { ok: false, output: '' } } };
    expect(paneContent(view, 'layout', 1)).toEqual({
      slot: null,
      state: 'current',
      stale: false,
      updating: false,
      invalid: true,
      trouble: null,
    });
  });

  it('never marks a current check output stale', () => {
    const view = {
      ...emptyView(),
      revision: 1,
      answers: { check: { ok: false, output: '{}' } },
      valid: { check: { revision: 1, output: '{}' } },
    };
    expect(paneContent(view, 'check', 1)).toEqual({
      slot: { revision: 1, output: '{}' },
      state: 'current',
      stale: false,
      updating: false,
      invalid: false,
      trouble: null,
    });
  });

  it('ignores answers of an older revision', () => {
    const view = { ...emptyView(), revision: 1, answers: { layout: { ok: false, output: '' } } };
    expect(paneContent(view, 'layout', 2).invalid).toBe(false);
  });
});

describe('nextTab', () => {
  it('wraps with the arrow keys and jumps with Home and End', () => {
    expect(nextTab('svg', 'ArrowRight')).toBe('text');
    expect(nextTab('diagnostics', 'ArrowRight')).toBe('svg');
    expect(nextTab('svg', 'ArrowLeft')).toBe('diagnostics');
    expect(nextTab('layout', 'Home')).toBe('svg');
    expect(nextTab('svg', 'End')).toBe('diagnostics');
    expect(nextTab('svg', 'x')).toBeNull();
  });
});

describe('loading and operation failure text', () => {
  it('words load and operation failures with the retry control name', () => {
    expect(failureText('Go', 'timed out after 30 seconds')).toBe(
      'The Go engine could not load: timed out after 30 seconds. Check your connection, then select Retry Go engine.',
    );
    expect(failureText('Rust', 'HTTP 404.')).toBe(
      'The Rust engine could not load: HTTP 404. Check your connection, then select Retry Rust engine.',
    );
    expect(operationFailureText('Rust', 'Layout', 'unreadable response.')).toBe(
      'The Rust engine could not render Layout: unreadable response. Select Retry Rust engine.',
    );
  });

  it('shows MiB with one decimal and falls back when the total is unusable', () => {
    expect(progressText(1572864, 5242880)).toBe('1.5 of 5.0 MiB');
    expect(progressText(1572864, null)).toBe('1.5 MiB');
    expect(progressText(6291456, 5242880)).toBe('6.0 MiB');
  });
});
