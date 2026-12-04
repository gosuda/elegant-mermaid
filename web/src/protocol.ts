import type { Op } from './core.js';

export type ToWorker =
  | { readonly type: 'init'; readonly base: string }
  | { readonly type: 'call'; readonly id: number; readonly op: Op; readonly source: string; readonly options: string };

export type FromWorker =
  | { readonly type: 'ready' }
  | { readonly type: 'failed'; readonly message: string }
  | { readonly type: 'result'; readonly id: number; readonly response: string }
  | { readonly type: 'error'; readonly id: number; readonly message: string };

export function messageOf(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}
