import { COPY_OK, COPY_REFUSED, COPY_UNSUPPORTED } from './defaults';
import { type SharePayload, shareUrl } from './share';

export interface ShareSnapshot {
  generation: number;
  baseHref: string;
  payload: SharePayload;
}

export interface ShareControllerDeps {
  supported: () => boolean;
  encode: (payload: SharePayload) => Promise<string>;
  writeClipboard: (url: string) => Promise<void>;
  currentGeneration: () => number;
  onState: (state: { sharedUrl: string | null; message: string | null }) => void;
}

export interface ShareController {
  copy: (snapshot: ShareSnapshot) => Promise<void>;
  invalidate: () => void;
}

export function createShareController(deps: ShareControllerDeps): ShareController {
  let requestSeq = 0;
  let clipboardQueue: Promise<void> = Promise.resolve();
  let lastShareMessage: string | null = null;

  function emit(sharedUrl: string | null, message: string | null): void {
    lastShareMessage = message;
    deps.onState({ sharedUrl, message });
  }

  return {
    invalidate(): void {
      requestSeq += 1;
      const clearMsg = lastShareMessage === COPY_OK || lastShareMessage === COPY_REFUSED ? '' : null;
      lastShareMessage = null;
      deps.onState({ sharedUrl: null, message: clearMsg });
    },

    async copy(snapshot: ShareSnapshot): Promise<void> {
      const id = ++requestSeq;
      emit(null, null);

      let url: string;
      try {
        if (!deps.supported()) {
          throw new Error('CompressionStream is not available');
        }
        const encoded = await deps.encode(snapshot.payload);
        url = shareUrl(snapshot.baseHref, encoded);
      } catch (error) {
        if (id === requestSeq && deps.currentGeneration() === snapshot.generation) {
          emit(null, error instanceof RangeError ? error.message : COPY_UNSUPPORTED);
        }
        return;
      }

      if (id !== requestSeq || deps.currentGeneration() !== snapshot.generation) {
        return;
      }

      const writeTask = clipboardQueue.then(async () => {
        if (id !== requestSeq || deps.currentGeneration() !== snapshot.generation) {
          return;
        }
        try {
          await deps.writeClipboard(url);
          if (id !== requestSeq) {
            return;
          }
          if (deps.currentGeneration() === snapshot.generation) {
            emit(null, COPY_OK);
          } else {
            emit(null, '');
          }
        } catch {
          if (id === requestSeq && deps.currentGeneration() === snapshot.generation) {
            emit(url, COPY_REFUSED);
          }
        }
      });
      clipboardQueue = writeTask.catch(() => {});
      await writeTask;
    },
  };
}
