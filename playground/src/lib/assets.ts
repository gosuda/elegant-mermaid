import { version } from '$app/env';
import { asset } from '$app/paths';

export const BUILD_VERSION = version;

export function staticUrl(file: string): string {
  return asset(file as Parameters<typeof asset>[0]);
}

/** Engine files keep their names from build to build, so the build version in the URL keeps a browser from pairing a
 * cached loader with a new `.wasm` file. */
export function engineUrl(file: string): string {
  return `${staticUrl(file)}?v=${version}`;
}

/** The Rust engine is the copy in the browser package, which the live example loads too, so the site holds it once. */
export const ENGINE_URLS = {
  go: { loader: 'wasm/wasm_exec.js', wasm: 'wasm/emd-go.wasm' },
  rust: { loader: 'web/wasm/elegant_mermaid_wasm.js', wasm: 'web/wasm/elegant_mermaid_wasm_bg.wasm' },
} as const;
