# Reproduce the proposal findings

[Proposal index](README.md) · [Shell check](#reproduce-the-geometry-check-with-bash) · [Editor](#exercise-the-editor-and-worker-paths) · [Contrast](#contrast-after-tinting-and-stroke-substitution) · [Layout](#count-layout-exceptions-and-isolate-crossing-costs)

Use a checkout of [6ca1236](https://github.com/gosuda/elegant-mermaid/tree/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3). Run each block separately from the repository root. The shell examples create temporary directories. The other checks read committed data. None requires installing project dependencies or regenerating reference output.

## Reproduce the geometry check with Bash

The geometry check changed in [#77](https://github.com/gosuda/elegant-mermaid/pull/77). The following example reproduces the earlier behavior on the pinned revision. On the merged code, both pipeline failures return 1.

The [pinned `_validate-one` recipe](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/Justfile#L303-L316) accepts the word `valid` even when a pipeline stage exits 2. Bash records that failure on the assignment. The following `test` discards the status.

Run this from the repository root at `6ca1236`. It extracts the recipe body, expands the file argument and runs Bash with temporary stand-ins for both engines and the validator. This tests shell control flow only. It requires no builds.

```bash
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  sed -n '/^_validate-one FILE:$/,/^$/{ /^_/d; s/^    //; s/{{ quote(FILE) }}/fixture.mmd/; p; }' Justfile > "$tmp/check"
  grep -q 'geomcheck validate' "$tmp/check"
  cd "$tmp"
  mkdir -p bin proofs/.lake/build/bin
  cat > bin/emd-go <<'SH'
#!/usr/bin/env bash
if [[ $1 == check ]]; then exit "$CHECK"; fi
printf '{}\n'
exit "$LAYOUT"
SH
  cp bin/emd-go bin/emd-rs
  cat > proofs/.lake/build/bin/geomcheck <<'SH'
#!/usr/bin/env bash
cat >/dev/null
printf '%s\n' "$VERDICT"
exit "$VALIDATOR"
SH
  chmod +x bin/emd-{go,rs} proofs/.lake/build/bin/geomcheck
  export CHECK LAYOUT VALIDATOR VERDICT
  while read -r CHECK LAYOUT VALIDATOR VERDICT; do
    status=0
    bash check </dev/null || status=$?
    printf '%s %s %s %s => %s\n' "$CHECK" "$LAYOUT" "$VALIDATOR" "$VERDICT" "$status"
  done <<'CASES'
0 0 0 valid
0 2 0 valid
0 0 2 valid
0 0 0 invalid
1 2 2 invalid
2 0 0 valid
CASES
)
```

| Check exit | Layout exit | Validator exit | Verdict | Observed exit | Required exit |
| ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 0 | 0 | valid | 0 | 0 |
| 0 | 2 | 0 | valid | **0** | 1 |
| 0 | 0 | 2 | valid | **0** | 1 |
| 0 | 0 | 0 | invalid | 1 | 1 |
| 1 | skipped | skipped | none | 0 | 0 |
| 2 | skipped | skipped | none | 1 | 1 |

Replacing lines 311 through 314 in a local copy with this conditional produced all six required exits. Both pipeline failures identified the engine, profile, file and exit status. Keep `set -uo pipefail` and the separate handling for check exit 1.

```bash
        if verdict="$("$engine" layout --profile "$profile" "$f" 2>/dev/null | proofs/.lake/build/bin/geomcheck validate 2>&1)"; then
          test "$verdict" = "valid" && continue
          echo "validate: $engine $profile $f: $verdict" >&2
        else
          echo "validate: $engine $profile $f: pipeline exit $?: $verdict" >&2
        fi
        exit 1
```

## Exercise the editor and worker paths

Run this command in Bash with Node.js 24.24.0 at the pinned revision. It copies modules into a temporary directory, adds import extensions for Node and extracts page handlers by line number. The editor, clipboard and worker are stand-ins. The parser, diagnostic merge, span conversion, share codec and worker client come from the checkout. The assertions describe the **observed baseline**. Regression tests should require the corrections below.

```bash
(
  set -eu
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  for m in defaults protocol diagnostics response engine-client view share; do
    sed -E "s|from '(\./[a-z-]+)'|from '\\1.mts'|g" "playground/src/lib/$m.ts" > "$d/$m.mts"
  done
  sed -n '317,324p;359,361p;444,519p' playground/src/routes/+page.svelte > "$d/probe.mts"
  cat >> "$d/probe.mts" <<'NODE'
import assert from 'node:assert/strict'
import { parseResponse } from './response.mts'
import { ENGINE_NAME } from './protocol.mts'
import { emptyView, paneContent } from './view.mts'
import { EngineClient } from './engine-client.mts'
import { COPY_OK, COPY_REFUSED, COPY_UNSUPPORTED } from './defaults.mts'
import { compressionSupported, encodeShare, decodeShare, shareUrl, fragmentPayload } from './share.mts'
import { diagnosticsMatch, mergeDiagnostics, editorRanges } from './diagnostics.mts'

let source = 'graph LR\nA', fixing = false, message = '', showSample = false
const editor = { getText: () => source, setText: text => text }
const a = source, b = 'graph LR\nB', fixed = 'flowchart LR\nA'
const guard = { latest: 1 }, bootDone = true, fixEngine = 'go'
const optionsJson = () => '{}', currentOptions = () => ({}), schedule = () => {}
const reply = (output, applied, ok = true, diagnostics = []) =>
  JSON.stringify({ ok, output, diagnostics, applied })
let result = reply(fixed, 1)
const clients = { go: { call: async () => result } }
const snapshots = { go: { state: 'ready' } }, explanations = new Map()

await applyFix()
assert.equal(source, fixed)
source = a
const pending = applyFix()
onSourceChange(b)
await pending
assert.deepEqual([source, message], [b, 'Applied 1 fix.'])
for (const raw of [reply('', 0, false), reply('', undefined), reply('', -1), reply('', 0)]) {
  source = a
  result = raw
  await applyFix()
  assert.equal(source, '')
}
assert.deepEqual(parseResponse(reply('', 0, true, [{}])).diagnostics, [])

const doc = 'A😀B'
const edit = { span: { start: 2, end: 5 }, new_text: 'X' }
const diagnostic = {
  code: 'probe/test', severity: 'warning', message: 'test', span: { start: 1, end: 5 },
  line: 1, column: 2, end_line: 1, end_column: 3, related: [], help: '',
  fixes: [{ title: 'Replace', safety: 'safe', edits: [edit] }]
}
const go = { source: doc, diagnostics: [diagnostic] }
const rust = { source: doc, diagnostics: [{ ...diagnostic, severity: 'error', fixes: [] }] }
assert.equal(diagnosticsMatch(go, rust), false)
const merged = mergeDiagnostics(go, rust)
assert.deepEqual(merged.map(m => [m.engine, m.diagnostic.severity]), [['Go and Rust', 'warning']])
const ranges = editorRanges(merged, doc.length)
assert.deepEqual(ranges[0].fixes[0].edits, [{ from: 1, to: 3, newText: 'X' }])
assert.equal(parseResponse(reply('', 0, true, [diagnostic, {}])).diagnostics.length, 1)

const view = emptyView()
view.valid.render_svg = { revision: 1, output: 'old' }
view.revision = 2
assert.equal(paneContent(view, 'render_svg', 2).stale, false)
result = 'unreadable'
await explainDiagnostic('probe/test')
result = reply('Useful help', 0)
assert.equal(await explainDiagnostic('probe/test'), 'No explanation is available for probe/test.')

const window = { location: { href: 'https://example.org/' } }
const navigator = { clipboard: { writeText: async () => { throw Error('denied') } } }
const theme = 'elegant-light', background = null, charset = 'unicode', maxWidth = null
let sharedUrl = null
source = a
await copyLink()
onSourceChange(b)
assert.equal((await decodeShare(fragmentPayload(new URL(sharedUrl).hash))).src, a)
assert.equal(source, b)

const calls = []
const worker = { postMessage(m) { if (m.type === 'call') calls.push(m) }, terminate() {} }
const client = new EngineClient({
  id: 'rust', createWorker: () => worker, loader: 'local', wasm: 'local', timeoutMs: 1
})
const send = data => worker.onmessage({ data })
client.start()
send({ type: 'ready' })
const task = client.call('layout', a, '{}', 1)
send({ type: 'result', id: calls[0].id, revision: 2, response: 'different revision' })
assert.equal(await task, 'different revision')
calls.length = 0
const jobs = Array.from({ length: 20 }, (_, i) =>
  client.call('layout', b, '{}', i + 3).then(() => 'done', () => 'rejected'))
assert.equal(calls.length, 20)
assert.equal(await Promise.race([jobs[0], new Promise(r => setTimeout(() => r('pending'), 25))]), 'pending')
client.dispose()
assert((await Promise.all(jobs)).every(state => state === 'rejected'))
console.log('Reproduced the editor and worker observations')
NODE
  node "$d/probe.mts"
)
```

| Case | Observation | Regression condition |
| --- | --- | --- |
| R1, R2 | A fix for A reported success after the editor changed to B. Four inconsistent replies replaced A with empty text. A valid fix also worked. | Preserve B and its history. Reject inconsistent fixes before calling the editor. |
| R3, R4 | The parser discarded the invalid member in both arrays. An edit starting inside the emoji became a replacement of the whole emoji. | Report a check failure on malformed data. Require exact byte boundaries for edits. Display ranges may still clamp. |
| U9 | The full diagnostic comparison detected disagreement. The merged row attributed the Go warning and its fix to both engines, hiding the Rust error in that row. | Retain the existing parity warning. Show both severities and identify who supplied the edit. |
| R5, R7, R8 | The pending slot looked current. The client accepted a matching call ID with a different revision and posted all 20 subsequent calls. Disposal rejected all 20. | Label previous output. Match the request revision too. Bound queued work and handle a missing response after startup. |
| R9, R10 | After clipboard refusal the manual link still decoded to A after an edit to B. A failed explanation remained cached after recovery. | Invalidate obsolete fallback links and evict failed lookups. |

The inconsistent replies and diagnostic disagreement are synthetic. No production engine was observed sending those replies. The 20 calls bypassed page debounce. These checks exercise isolated functions and do not establish browser scheduling, undo behavior or end-to-end latency.

## Contrast after tinting and stroke substitution

Run from the root of [6ca1236](https://github.com/gosuda/elegant-mermaid/tree/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3) with Node.js 24.24.0. This uses the first nine entries in `spec/data/themes.json`, the built-ins at that revision, and the generated linear color table. The two trial surfaces come from the [theme study](themes.md). Each theme has twelve possible series indices. A plate is a solid background behind a label. The style count uses final line color and dash pattern. The faint count uses the proposed ribbon target of 3 against the canvas.

```sh
node --input-type=module <<'NODE'
import { readFileSync } from 'node:fs'
import assert from 'node:assert/strict'
const read = path => readFileSync(path, 'utf8')
const themes = JSON.parse(read('spec/data/themes.json')).slice(0, 9)
const linear = read('internal/gen/lin16.go').split('{')[1].match(/\d+/g).map(Number)
assert.equal(linear.length, 256)
const rgb = hex => [...Buffer.from(hex.slice(1), 'hex')]
const tint = (hex, bg) => '#' + Buffer.from(rgb(hex).map((c, i) =>
  Math.floor((2*c + 3*rgb(bg)[i] + 2)/5))).toString('hex')
function y(hex) {
  const [r, g, b] = rgb(hex).map(c => linear[c])
  return Math.floor((2126*r + 7152*g + 722*b)/10000) + 3277
}
const ratio = (a,b) => Math.max(y(a),y(b)) / Math.min(y(a),y(b))
const show = r => (Math.floor(100*r)/100).toFixed(2)
for (const [name, trial] of [['elegant-light', '#f9f9fb'], ['elegant-dark', '#212225']]) {
  const t = themes.find(s => s.name === name).tokens
  const colors = Object.keys(t).filter(k => /^(error|success|warning|series[0-9]+)$/.test(k))
  const fallback = s => colors.filter(k => [s, t.bg].some(c => ratio(t[k], c) < 3))
  assert.deepEqual(fallback(t.surface), fallback(trial))
  for (const role of ['fg','muted','border','line','accent']) {
    const min = ['fg','muted'].includes(role) ? 4.5 : 3
    assert([t.bg, t.surface, trial].every(c => ratio(t[role], c) >= min))
    console.log(name, role, show(ratio(t[role], t.surface)), show(ratio(t[role], trial)))
  }
  console.log(name, 'canvas vs node', show(ratio(t.bg, t.surface)), show(ratio(t.bg, trial)))
}
let total = 0
for (const {name, tokens: t} of themes) {
  const plates = [], faint = [], styles = new Set()
  for (let i=0; i<12; i++) {
    const raw = t['series'+i], card = tint(raw, t.bg)
    const label = ratio(t.fg, card)
    if (label < 4.5) plates.push(i)
    const ink = [t.bg, t.surface].every(c => ratio(raw,c) >= 3) ? raw : t.line
    styles.add(ink + '/' + i%3)
    const ribbon = tint(ink,t.bg), flow = ratio(ribbon,t.bg)
    if (flow < 3) faint.push(i)
    if (name === 'nord' && !i) console.log(name,t.fg,card,show(label))
    if (name === 'elegant-light' && (i===0 || i===6)) console.log(i,ink,i%3,ribbon,show(flow))
  }
  total += plates.length
  console.log(name, 'plates', plates.join(',') || '-', 'styles', styles.size, 'faint', faint.length)
}
console.log('plates needed', total, 'of', themes.length*12)
const white = '#ffffff', black = '#000000'
console.log('raw vs composited', show(ratio(black,white)), show(ratio(tint(black,white),white)))
NODE
```

| Check | Result at this revision |
| --- | --- |
| T1 · Neutral surfaces | All five roles pass on the existing and trial surfaces. Substitution sets stay the same. Canvas to node contrast falls from 1.09 to 1.02 in light mode and 1.26 to 1.18 in dark mode. |
| T5 · Branch labels | 15 of 108 pairs need a plate. Nord indices 0, 2, 6 and 10 need one. Index 0 gives 4.33 for `#eceff4` on `#5e7281`. |
| T6 · Line styles | The twelve elegant-light indices yield eight styles. Indices 0 and 6 both use solid `#0d74ce`. Catppuccin Latte yields seven styles. |
| T7 · Thin ribbons | All twelve elegant-light and eleven elegant-dark ribbons fall below 3. Light index 0 becomes `#9cc6ea` at 1.75. |
| V7 · Alpha control | Black at 40% opacity over white gives `#999999`. The integer rule gives 20.99 for opaque black and 2.84 after blending. A browser test should reject this translucent sample. |

These are calculations on opaque canvases. The branch count covers possible pairs. It does not count affected diagrams. Verify plate placement, overlapping paths, anti-aliasing and the synthetic alpha control in the relevant renderer or browser.

## Count layout exceptions and isolate crossing costs

Run from the repository root at [6ca1236](https://github.com/gosuda/elegant-mermaid/tree/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3). Tested with Node.js 24.24.0. This reads the committed vector scores and applies [quality-metrics-41](https://github.com/gosuda/elegant-mermaid/blob/6ca123645c6d3f1a7b9381d36ca624bb2d43e6d3/spec/quality-metrics.md#L120-L121).

```sh
node --input-type=module <<'NODE'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const paths = readFileSync('corpus/quality-corpus.txt', 'utf8').trimEnd().split(/\r?\n/)
const { fixtures, crossings, exceptions } = JSON.parse(
  readFileSync('corpus/quality-exceptions.json', 'utf8')
)
const listed = new Set(paths)
assert.equal(paths.length, fixtures)
assert.equal(listed.size, fixtures)
for (const {path, ours, dagre, elk} of exceptions) {
  assert(listed.delete(path), 'Missing or duplicate path ' + path)
  assert(100 * ours.soft_cost > 120 * Math.min(dagre.soft_cost, elk.soft_cost), path)
}
const clean = exceptions.filter(e => e.ours.crossings === 0)
const allClean = clean.filter(e => e.dagre.crossings === 0 && e.elk.crossings === 0)
const gap = e => e.ours.soft_cost - Math.min(e.dagre.soft_cost, e.elk.soft_cost)
const sum = rows => rows.reduce((n, e) => n + gap(e), 0)
console.log('sum of score gaps', sum(allClean), 'of', sum(exceptions))
console.log('largest among the zero-crossing triples', allClean.toSorted((a,b) => gap(b) - gap(a))[0])
const limit = Math.floor(fixtures / 20)
const counted = exceptions.reduce((sum, e) => sum + e.ours.crossings, 0)
console.log({ fixtures, exceptions: exceptions.length, limit, gap: exceptions.length - limit })
console.log({ clean: clean.length, allClean: allClean.length, counted, crossings })
for (const kind of new Set(paths.map(p => p.split('/')[1]))) {
  const matches = p => p.startsWith('corpus/' + kind + '/')
  console.log(kind, exceptions.filter(e => matches(e.path)).length, '/', paths.filter(matches).length)
}
NODE
```

Expected counts are **805 exceptions in 2,075 fixtures**, 702 above the advisory limit of 103. Of the 745 exceptions with zero crossings in Elegant Mermaid, **680 also have zero crossings in both reference layouts**. Start the cost breakdown with those 680. Crossing counts cannot explain their score gap.

The 680 rows contribute 12,802 of the 23,377 summed cost difference across exception rows. Each row uses its lower reference cost. The largest difference among those 680 comes from the parallel edge bundle, 284 versus 121. The difference is a comparison with other algorithms. It does not predict how much cost a change can remove.

The exception rows account for 416 of the 629 total crossings. The file gives no individual scores for the remaining fixtures. This check cannot detect omitted exceptions, establish the dominant cost term or replace a fresh `just quality` run.
