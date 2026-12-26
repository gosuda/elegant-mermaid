import { ENGINE_NAME, type EngineId } from './protocol';
import { parseResponse } from './response';

export interface ExplanationTarget {
  engine: EngineId;
  ready: boolean;
  version: string;
  call(code: string): Promise<string>;
}

export interface ExplanationCache {
  explain(code: string): Promise<string>;
  clear(): void;
}

export function createExplanationCache(resolveTarget: () => ExplanationTarget): ExplanationCache {
  const settled = new Map<string, string>();
  const inFlight = new Map<string, Promise<string>>();

  return {
    explain(code: string): Promise<string> {
      const target = resolveTarget();
      if (!target.ready) {
        return Promise.resolve(`Explanation of ${code} is waiting for the ${ENGINE_NAME[target.engine]} engine.`);
      }
      const key = `${target.engine}:${target.version}:${code}`;
      const cached = settled.get(key);
      if (cached !== undefined) {
        return Promise.resolve(cached);
      }
      const active = inFlight.get(key);
      if (active !== undefined) {
        return active;
      }

      const request = (async () => {
        try {
          const raw = await target.call(code);
          const response = parseResponse(raw);
          if (response === null) {
            return `Could not explain ${code}: unreadable response.`;
          }
          if (response.ok && response.output !== '') {
            settled.set(key, response.output);
            return response.output;
          }
          return `No explanation is available for ${code}.`;
        } catch (error) {
          return `Could not explain ${code}: ${error instanceof Error ? error.message : String(error)}`;
        } finally {
          inFlight.delete(key);
        }
      })();

      inFlight.set(key, request);
      return request;
    },
    clear(): void {
      settled.clear();
      inFlight.clear();
    },
  };
}
