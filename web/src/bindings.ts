/** The `emdCall` entry of the wasm-bindgen module, as spec/wasm-interface.md fixes it. */
export interface Bindings {
  emdCall(op: string, source: string, optionsJson: string): string;
}

interface Module extends Bindings {
  default(input: { module_or_path: URL }): Promise<unknown>;
}

/** Loads the wasm-bindgen module and its `.wasm` file from the `wasm/` folder below `base`. */
export async function loadBindings(base: URL): Promise<Bindings> {
  const module: Module = await import(new URL('wasm/elegant_mermaid_wasm.js', base).href);
  await module.default({ module_or_path: new URL('wasm/elegant_mermaid_wasm_bg.wasm', base) });
  return module;
}
