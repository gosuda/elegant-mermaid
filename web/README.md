# elegant-mermaid-web

Render, check, lint, and fix Mermaid diagrams in the browser. The package runs the Rust engine of [elegant-mermaid](https://github.com/gosuda/elegant-mermaid) as WebAssembly. For equivalent CLI commands, see the function table below.

Run `just web-package` from the repository root to build both entry points in `web/dist/`:

- `auto.js` renders the Mermaid blocks of a page. Add it with one script tag.
- `index.js` is an ES module with `init`, `render`, `check`, `lint`, `fix`, and `version`.

The package is not on npm yet. The GitHub Pages site serves the current deployment at `https://gosuda.github.io/elegant-mermaid/web/`, and the [live example](https://gosuda.github.io/elegant-mermaid/live) uses it.

## Render the blocks of a page

```html
<script type="module" src="https://gosuda.github.io/elegant-mermaid/web/auto.js"></script>
```

The script renders each `pre.mermaid`, `div.mermaid`, and `code.language-mermaid` element. mermaid.js renders the same `pre.mermaid` and `div.mermaid` blocks, so a page that uses mermaid.js can switch by replacing its script tag. When a `code` block is the only element in a `pre`, the block is the `pre`.

The script:

- leaves each block where it is and does not change it: an adopted style sheet hides it, and the output shows in a `div class="emd-diagram"` right after it; for a `code` block that is the only element in a `pre`, the `pre` is hidden and the `div` follows the `pre`;
- decides which elements match the selector as if those `div` elements were not in the page, so a `data-emd-selector` such as `main > pre:last-child` or `h2 + pre` keeps its blocks; with a selector that has `+`, `~`, or a pseudo-class, the script takes the `div` elements out of the page while it checks the selector after each change, so a diagram then loses its scroll position and focus;
- renders blocks that the page adds or marks as Mermaid later, and renders a block again when its source text or effective render options change;
- removes that `div`, which shows the block again, when the block leaves the page or stops matching the selector, for example when the page changes the class of a `code` block to another language;
- puts the output in an open shadow root, so the styles of one diagram do not change another diagram or the page;
- shows a summary and the diagnostics of a block that does not render, in place of the diagram;
- loads the engine at the first matching block and adds Inter unless you set `data-emd-fonts="false"`.

### Options

Set an option on a block to override the script tag. If a `code` block is the only element in its parent `pre`, the script checks `code`, then `pre`, then the script tag. The first value applies.

| Attribute | Values | Default |
| --- | --- | --- |
| `data-emd-format` | `svg` or `text` | `svg` |
| `data-emd-theme` | `auto` or a theme name, such as `github-dark` | `auto` |
| `data-emd-light-theme` | the theme for `auto` in the light colour scheme | `elegant-light` |
| `data-emd-dark-theme` | the theme for `auto` in the dark colour scheme | `elegant-dark` |
| `data-emd-charset` | `unicode` or `ascii`, for text | `unicode` |
| `data-emd-background` | a colour such as `#ffffff`, for SVG | the theme background |
| `data-emd-max-width` | a whole number of pixels for SVG, or of columns for text | no limit |

These attributes apply on the script tag only:

| Attribute | Effect |
| --- | --- |
| `data-emd-worker="false"` | Runs the engine on the main thread instead of in a Web Worker. |
| `data-emd-fonts="false"` | Does not add the Inter font faces. Use it when the page loads Inter itself. |
| `data-emd-selector` | Replaces the CSS selector of the blocks. |

The `auto` theme follows `prefers-color-scheme`. To follow your page’s theme switch, set `data-emd-theme` on the script tag. Only blocks whose effective theme changes render again.

### State, events, and styles

- The `div` after each block holds the shadow root and has `data-emd-state="pending"`, `"rendered"`, or `"error"`, and `aria-busy="true"` while it renders.
- After each render the block fires a bubbling `emd-render` event with `detail` `{ ok, diagnostics }`; for a `code` block in a `pre`, the `code` element fires it.
- Style the output with `::part(diagram)`, `::part(problem)`, `::part(summary)`, `::part(diagnostics)`, `::part(excerpt)`, and `::part(help)`, or set the custom properties `--emd-error`, `--emd-border`, and `--emd-font-mono`.
- Importing `auto.js` starts rendering and observing the document. To render blocks inside a separate shadow root, import `{ run }` from the same module and call `run(shadowRoot)`.

## Call the engine from your code

```js
import { init, render, check, lint, fix, version } from 'https://gosuda.github.io/elegant-mermaid/web/index.js';

await init();
const { ok, svg, diagnostics } = await render('flowchart LR\n  A --> B\n', { theme: 'github-dark' });
const { text } = await render('flowchart LR\n  A --> B\n', { format: 'text', charset: 'ascii', maxWidth: 80 });
const report = await check('flowchart LR\n  A[Start --> B\n');
const warnings = await lint('flowchart LR\n  A --> B\n', { severity: { 'common/acc-title-missing': 'warning' } });
const { source: fixed, applied } = await fix('flowchart LR\n  A -> B\n', { unsafe: false });
```

| Function | CLI command | Result |
| --- | --- | --- |
| `render(source, { theme, background, maxWidth })` | `emd render -e svg` | `{ ok, format: 'svg', svg, diagnostics }` |
| `render(source, { format: 'text', theme, charset, maxWidth })` | `emd render -e text --color never` | `{ ok, format: 'text', text, diagnostics }` |
| `check(source)` | `emd check --output-format json -` | `{ ok, diagnostics }` |
| `lint(source, { select, ignore, severity })` | `emd lint --output-format json -` with that `lint` object in `emd.json` | `{ ok, diagnostics }` |
| `fix(source, { select, ignore, severity, unsafe })` | `emd lint --fix -`, and `--unsafe-fixes` with `unsafe: true` | `{ source, applied, diagnostics }` |
| `version()` | `emd --version` | a string such as `emd 0.2.0` |

An absent option takes the CLI default. `ok` is `false` when a diagnostic has severity `error`; `svg` and `text` are then empty. Each diagnostic has the schema v1 shape of `emd check --output-format json`, with spans in UTF-8 byte offsets. A rejected option, such as a negative `maxWidth`, rejects the call with the error `elegant-mermaid: invalid option: max_width`.

`init` loads the engine that the functions use, once per page:

- `init()` runs the engine in a module Web Worker. When the package comes from another origin, the worker starts through a `blob:` module.
- `init({ worker: false })` runs the engine on the main thread and resolves to an engine whose methods return their results synchronously, such as `engine.render(source).svg`.
- `init({ base })` loads `worker.js` and `wasm/` from another folder. The ES module loads no fonts; `auto.js` adds the Inter faces from the `fonts/` folder beside it.

A later `init` call without options, or with the same options, returns the same engine; other options reject. The functions call `init()` themselves when the page has not.

## Host it yourself

Download `elegant-mermaid-web-v0.2.0.tar.gz` from [GitHub Releases](https://github.com/gosuda/elegant-mermaid/releases/tag/v0.2.0) (see [`docs/releases.md`](../docs/releases.md) for checksum verification), or run `just web-package` to build the package from source into `web/dist`. Serve the extracted `elegant-mermaid-web-v0.2.0` folder (or `web/dist`) as it is:

- serve `.wasm` files as `application/wasm`;
- send `Access-Control-Allow-Origin` when pages on other origins load it.

`just web-check` runs Biome and the TypeScript checks. `just web-e2e` runs the Playwright tests: the ES module against the native `emd` binary, and the script tag on fixture pages.

## License

Apache-2.0 for the engine and the package code, OFL-1.1 for the Inter fonts in `fonts/`, and Unicode-3.0 for the Unicode data. `just web-package` copies `LICENSE`, `NOTICE`, and `THIRD_PARTY_NOTICES.md` into `web/dist`.
