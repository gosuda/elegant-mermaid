import { type Bindings, loadBindings } from './bindings.js';
import { type FromWorker, messageOf, type ToWorker } from './protocol.js';

let bindings: Bindings | null = null;

function post(message: FromWorker): void {
  globalThis.postMessage(message);
}

function call(message: Extract<ToWorker, { type: 'call' }>): void {
  if (bindings === null) {
    post({ type: 'error', id: message.id, message: 'the engine is not ready' });
    return;
  }
  try {
    post({ type: 'result', id: message.id, response: bindings.emdCall(message.op, message.source, message.options) });
  } catch (error) {
    post({ type: 'error', id: message.id, message: messageOf(error) });
  }
}

globalThis.addEventListener('message', (event: MessageEvent<ToWorker>) => {
  const message = event.data;
  if (message.type === 'call') {
    call(message);
    return;
  }
  loadBindings(new URL(message.base)).then(
    (loaded) => {
      bindings = loaded;
      post({ type: 'ready' });
    },
    (error: unknown) => post({ type: 'failed', message: messageOf(error) }),
  );
});
