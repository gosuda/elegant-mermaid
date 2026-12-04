export const DROP_IN_URL = 'https://gosuda.github.io/elegant-mermaid/web/auto.js';

export const SCRIPT_SNIPPET = `<script type="module" src="${DROP_IN_URL}"></script>`;

export const MODULE_SNIPPET = `import { init, render, fix } from 'https://gosuda.github.io/elegant-mermaid/web/index.js';

await init();
const { ok, svg, diagnostics } = await render('flowchart LR\\n  A --> B\\n');
const { source, applied } = await fix('flowchart LR\\n  A -> B\\n');`;

export const FLOWCHART = `flowchart LR
  A[Write] --> B{Valid?}
  B -->|yes| C[Render]
  B -->|no| D[Fix]
  D --> B
`;

export const SEQUENCE = `sequenceDiagram
  participant Page
  participant Worker
  Page->>Worker: render(source)
  Worker-->>Page: SVG and diagnostics
`;

export const STATE = `stateDiagram-v2
  direction LR
  [*] --> Draft
  Draft --> Review
  Review --> Published
  Published --> [*]
`;

export const TEXT = `flowchart LR
  A[Source] --> B[Engine] --> C[Text]
`;

export const BROKEN = `flowchart LR
  A[Start --> B
`;

export const TRY = `flowchart LR
  Edit --> Render --> Share
`;

/** Copies the editor text into the live block; the drop-in script sees the change and renders it again. */
export const TRY_SCRIPT = `<script type="module">
const source = document.getElementById('try-source');
const diagram = document.getElementById('try-diagram');
source.addEventListener('input', () => {
  diagram.textContent = source.value;
});
</script>`;
