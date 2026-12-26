import { describe, expect, it } from 'vitest';
import { createExplanationCache } from './explain';

function reply(output: string, ok = true): string {
  return JSON.stringify({ ok, output, diagnostics: [], applied: 0 });
}

describe('createExplanationCache', () => {
  it('shares simultaneous in-flight lookups and caches successful explanations locally', async () => {
    let calls = 0;
    let release: (value: string) => void = () => {};
    const cache = createExplanationCache(() => ({
      engine: 'go',
      ready: true,
      version: '0.1.0',
      call: () => {
        calls += 1;
        return new Promise<string>((resolve) => {
          release = resolve;
        });
      },
    }));

    const first = cache.explain('flowchart/arrow-invalid');
    const second = cache.explain('flowchart/arrow-invalid');
    expect(calls).toBe(1);

    release(reply('Use --> for a solid flowchart link.'));
    await expect(Promise.all([first, second])).resolves.toEqual([
      'Use --> for a solid flowchart link.',
      'Use --> for a solid flowchart link.',
    ]);

    await expect(cache.explain('flowchart/arrow-invalid')).resolves.toBe('Use --> for a solid flowchart link.');
    expect(calls).toBe(1);
  });

  it('evicts unreadable, empty, rejected, and waiting lookups so subsequent hovers recover', async () => {
    let ready = false;
    let mode: 'unreadable' | 'failed' | 'throw' | 'ok' = 'unreadable';
    let calls = 0;
    const cache = createExplanationCache(() => ({
      engine: 'rust',
      ready,
      version: '0.1.0',
      call: async () => {
        calls += 1;
        if (mode === 'unreadable') {
          return 'not-json';
        }
        if (mode === 'failed') {
          return reply('', false);
        }
        if (mode === 'throw') {
          throw new Error('worker reset');
        }
        return reply('Add the closing bracket.');
      },
    }));

    await expect(cache.explain('flowchart/unclosed-node-bracket')).resolves.toBe(
      'Explanation of flowchart/unclosed-node-bracket is waiting for the Rust engine.',
    );
    expect(calls).toBe(0);

    ready = true;
    await expect(cache.explain('flowchart/unclosed-node-bracket')).resolves.toContain('unreadable response');
    mode = 'failed';
    await expect(cache.explain('flowchart/unclosed-node-bracket')).resolves.toBe(
      'No explanation is available for flowchart/unclosed-node-bracket.',
    );
    mode = 'throw';
    await expect(cache.explain('flowchart/unclosed-node-bracket')).resolves.toContain('worker reset');
    mode = 'ok';
    await expect(cache.explain('flowchart/unclosed-node-bracket')).resolves.toBe('Add the closing bracket.');
    await expect(cache.explain('flowchart/unclosed-node-bracket')).resolves.toBe('Add the closing bracket.');
    expect(calls).toBe(4);
  });

  it('keys cached explanations by engine and engine version so version upgrades do not reuse stale text', async () => {
    let version = '0.1.0';
    let calls = 0;
    const cache = createExplanationCache(() => ({
      engine: 'go',
      ready: true,
      version,
      call: async () => {
        calls += 1;
        return reply(`Help from ${version}`);
      },
    }));

    await expect(cache.explain('probe/test')).resolves.toBe('Help from 0.1.0');
    await expect(cache.explain('probe/test')).resolves.toBe('Help from 0.1.0');
    expect(calls).toBe(1);

    version = '0.2.0';
    await expect(cache.explain('probe/test')).resolves.toBe('Help from 0.2.0');
    expect(calls).toBe(2);
  });
});
