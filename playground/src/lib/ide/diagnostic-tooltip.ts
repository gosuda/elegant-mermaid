import type { EditorRange } from '../diagnostics';

export function renderDiagnosticTooltip(range: EditorRange, explain: (code: string) => Promise<string>): HTMLElement {
  const root = document.createElement('div');
  root.className = 'ide-diagnostic-tooltip';

  const message = document.createElement('strong');
  message.textContent = range.message;
  root.append(message);

  if (range.help !== '') {
    const help = document.createElement('p');
    help.textContent = range.help;
    root.append(help);
  }

  for (const suggestion of range.unsafeSuggestions) {
    const help = document.createElement('p');
    help.textContent = `Unsafe suggestion (not applied): ${suggestion}`;
    root.append(help);
  }

  const explanation = document.createElement('pre');
  explanation.className = 'ide-diagnostic-explanation';
  explanation.setAttribute('aria-label', `Explanation of ${range.code}`);
  explanation.textContent = 'Loading explanation…';
  root.append(explanation);
  void explain(range.code).then(
    (text) => {
      explanation.textContent = text;
    },
    () => {
      explanation.textContent = `No explanation is available for ${range.code}.`;
    },
  );
  return root;
}
