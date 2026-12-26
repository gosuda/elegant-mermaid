# elegant-mermaid

Render, check, and lint Mermaid diagrams as SVG, PNG, or terminal text, without a browser.

[![ci](https://github.com/gosuda/elegant-mermaid/actions/workflows/ci.yml/badge.svg)](https://github.com/gosuda/elegant-mermaid/actions/workflows/ci.yml) [![crates.io](https://img.shields.io/crates/v/emd-cli?style=flat)](https://crates.io/crates/emd-cli) [![license](https://img.shields.io/github/license/gosuda/elegant-mermaid?style=flat)](LICENSE)

[![Built with Depot](https://depot.dev/badges/built-with-depot.svg)](https://depot.dev?utm_source=gosuda)

elegant-mermaid gives you the `emd` command and libraries for Go, Rust, and Node.js. Use it to draw a diagram in your terminal, render SVG or PNG in a build, or check every diagram in a docs folder in CI. The standalone `emd` binary needs no browser, JavaScript runtime, network access, or host fonts. For reproducible output, use the same version, source, configuration, output format, theme, and color settings.

```sh
printf 'flowchart LR\n  A[Start] --> B[Choice]\n  B --> C[Done]\n' | emd render -e text
#
#  ┌───────┐   ┌────────┐   ┌──────┐
#  │ Start ├───▶ Choice ├───▶ Done │
#  └───────┘   └────────┘   └──────┘
#
```

The three diagram rows are the same bytes the repository ships as the text-render golden at [`internal/cells/testdata/render/demo.txt`](../../internal/cells/testdata/render/demo.txt); the command adds one blank line on each side and one leading space on each row.

## Why use it

- **One binary, no browser:** `emd` renders without a JavaScript runtime or a DOM; the npm package ships the compiled binary behind a small Node launcher, so the npm command still needs Node.js.
- **Two engines, one output:** `just parity` compares the Go and Rust engines’ output byte for byte across the tracked diagram corpus.
- **Text beyond Latin:** CJK text, emoji, and mathematical and technical symbols draw from Noto fallback fonts bundled beside Inter, in PNG and in SVG drawn as paths, and no diagram changes layout.
- **33 diagram kinds:** from flowchart and sequence to gantt, sankey, and railroad. The full list is under [Diagram kinds](#diagram-kinds).
- **Checker and linter:** stable diagnostic codes, safe automatic fixes, and text, JSON, SARIF, or GitHub annotation output.
- **Integer geometry:** layout uses no floating point. A Lean 4 model in [`proofs/`](../../proofs) checks layouts against hard geometry constraints.

## Examples

<!-- examples:start -->

[Live gallery](https://gosuda.github.io/elegant-mermaid/gallery/) · [Playground](https://gosuda.github.io/elegant-mermaid/) · [Compare with Mermaid](#compared-with-mermaid)

### CI pipeline

If tests pass, the pipeline builds and scans the release before deploying it to staging. Otherwise, it reports the failure.

![CI pipeline](../../docs/examples/ci-pipeline.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/ci-pipeline.mmd)

```text
flowchart LR
  commit[Push] --> test[Run tests]
  test -->|pass| build[Build]
  test -->|fail| report[Report failure]
  build --> scan[Scan]
  scan --> deploy[Deploy to staging]
```

[Terminal output](../../docs/examples/ci-pipeline.txt)

```text
                          ┌──────┐     ┌───────┐        ┌──────┐   ┌───────────────────┐
                          │ pass └─────▶ Build ├────────▶ Scan ├───▶ Deploy to staging │
 ┌──────┐   ┌───────────┐ │            └───────┘        └──────┘   └───────────────────┘
 │ Push ├───▶ Run tests ├─┘
 └──────┘   └───────────┴────────┐ ┌────────────────┐
                            fail └─▶ Report failure │
                                   └────────────────┘

```

</details>

### Passkey sign-in

A user, an application, and an authentication service complete a passkey challenge.

![Passkey sign-in](../../docs/examples/auth-flow.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/auth-flow.mmd)

```text
sequenceDiagram
  actor User
  participant App
  participant Auth as Auth service
  User->>App: Sign in with email
  App->>Auth: Start passkey challenge
  Auth-->>App: Challenge
  App-->>User: Prompt for passkey
  User->>App: Verify with device
  App->>Auth: Signed challenge
  Auth-->>App: Session token
  App-->>User: Signed in
```

[Terminal output](../../docs/examples/auth-flow.txt)

```text
  ╭──────────╮            ╭──────────╮                ╭────────────╮
  │   User   │            │   App    │                │Auth service│
  ╰──────────╯            ╰──────────╯                ╰────────────╯
        ╷                       ╷                            ╷
        │                       │                            │
        │                       │                            │
        │  Sign in with email   │                            │
        ├───────────────────────▶                            │
        │                       │                            │
        │                       │  Start passkey challenge   │
        │                       ├────────────────────────────▶
        │                       │                            │
        │                       │         Challenge          │
        │                       ◀┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┤
        │                       │                            │
        │  Prompt for passkey   │                            │
        ◀┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┤                            │
        │                       │                            │
        │  Verify with device   │                            │
        ├───────────────────────▶                            │
        │                       │                            │
        │                       │     Signed challenge       │
        │                       ├────────────────────────────▶
        │                       │                            │
        │                       │       Session token        │
        │                       ◀┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┤
        │                       │                            │
        │       Signed in       │                            │
        ◀┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┄┤                            │
        ╵                       ╵                            ╵
```

</details>

<details>
<summary>Show 9 more examples</summary>

### Order lifecycle

The warehouse packs and ships paid orders. An expired payment cancels the order.

![Order lifecycle](../../docs/examples/order-state.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/order-state.mmd)

```text
stateDiagram-v2
  state "Awaiting payment" as Pending
  [*] --> Draft
  Draft --> Pending
  Pending --> Paid
  Pending --> Cancelled: Expired
  Paid --> Packed
  Packed --> Shipped
  Shipped --> Delivered
  Delivered --> [*]
  Cancelled --> [*]
```

[Terminal output](../../docs/examples/order-state.txt)

```text
             ●
             │
             │
             │
         ┌───▼───┐
         │ Draft │
         └───┬───┘
             │
             │
             │
   ┌─────────▼────────┐
   │ Awaiting payment │
   └─────┬──────┬─────┘
         │      │
         │      │
         │      │
   ┌─────▼┐     │
   │ Paid │     │Expired
   └───┬──┘     │
       │        │
       │        │
       │        │
  ┌────▼───┐  ┌─▼─────────┐
  │ Packed │  │ Cancelled │
  └────┬───┘  └─────┬─────┘
       │            │
       │            │
       │            │
  ┌────▼────┐       │
  │ Shipped │       │
  └────┬────┘       │
       │            │
       │            │
       │            │
 ┌─────▼─────┐      │
 │ Delivered │      │
 └─────┬─────┘      │
       │            │
       │     ┌──────┘
       └─────┤
             │
             ◉

```

</details>

### Store schema

Customers, orders, line items, and products with keys and cardinalities.

![Store schema](../../docs/examples/store-schema.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/store-schema.mmd)

```text
erDiagram
  CUSTOMER ||--o{ ORDER : places
  ORDER ||--|{ LINE_ITEM : contains
  PRODUCT ||--o{ LINE_ITEM : describes
  CUSTOMER {
    int id PK
    string email UK
    string name
  }
  ORDER {
    int id PK
    int customer_id FK
    string status
  }
  LINE_ITEM {
    int order_id FK
    int product_id FK
    int quantity
  }
  PRODUCT {
    int id PK
    string sku UK
    decimal price
  }
```

[Terminal output](../../docs/examples/store-schema.txt)

```text
    ┌───────────────────┐
    │     CUSTOMER      │
    ├────────┬──────┬───┤
    │ int    │id    │PK │
    │ string │email │UK │
    │ string │name  │   │
    └──────1─┴──────┴───┘
           │
           │
           │places
           │
           │
 ┌─────────*───────────────┐ ┌────────────────────┐
 │          ORDER          │ │      PRODUCT       │
 ├────────┬────────────┬───┤ ├─────────┬──────┬───┤
 │ int    │id          │PK │ │ int     │id    │PK │
 │ int    │customer_id │FK │ │ string  │sku   │UK │
 │ string │status      │   │ │ decimal │price │   │
 └────────1────────────┴───┘ └─────1───┴──────┴───┘
          │                        │
          │                        │
          │contains                │describes
          │                        │
          └────────────┐       ┌───┘
                       │       │
                ┌──────+───────*──────┐
                │      LINE_ITEM      │
                ├─────┬───────────┬───┤
                │ int │order_id   │FK │
                │ int │product_id │FK │
                │ int │quantity   │   │
                └─────┴───────────┴───┘

```

</details>

### Release plan

A fixed-date release schedule covering preparation, implementation, and verification.

![Release plan](../../docs/examples/release-plan.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/release-plan.mmd)

```text
gantt
  title Release 2.4 plan
  dateFormat YYYY-MM-DD
  excludes weekends
  section Prepare
  Scope review       :done, scope, 2026-01-05, 4d
  API design         :done, api, after scope, 5d
  section Build
  Implementation     :active, build, after api, 10d
  Documentation      :docs, after api, 8d
  section Verify
  Release candidate  :rc, after build, 3d
  Production launch  :milestone, launch, after rc, 0d
```

[Terminal output](../../docs/examples/release-plan.txt)

```text
                                                                   Release 2.4 plan



 Prepare


          ┌────────────────┐ Scope review [done]
          └────────────────┘

                           ┌─────────────────────────────┐ API design [done]
                           └─────────────────────────────┘

 Build


                                                         ┌────────────────────────────────────────────────────────────┐ Implementation [active]
                                                         └────────────────────────────────────────────────────────────┘

                                                         ┌───────────────────────────────────────────────────┐ Documentation
                                                         └───────────────────────────────────────────────────┘

 Verify


                                                                                                    Release candidate ┌─────────────────────┐
                                                                                                                      └─────────────────────┘

                                                                                                                         Production launch ◆


          ┌───────┬────────┬────────┬───────┬────────┬────────┬───────┬────────┬────────┬───────┬────────┬────────┬───────┬────┬───────┬────╴
          ╵       ╵        ╵        ╵       ╵        ╵        ╵       ╵        ╵        ╵       ╵        ╵        ╵       ╵    ╵       ╵
     2026-01-05       2026-01-09       2026-01-13        2026-01-17       2026-01-21       2026-01-25        2026-01-29   2026-02-01

```

</details>

### Developer portal map

Learning, building, and operating topics branch from a developer portal.

![Developer portal map](../../docs/examples/team-topics.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/team-topics.mmd)

```text
mindmap
  root((Developer portal))
    Learn
      Quick start
      API reference
      Example gallery
    Build
      Local preview
      Component library
      Release checklist
    Operate
      Status history
      Support guides
      Incident reviews
```

[Terminal output](../../docs/examples/team-topics.txt)

```text

                                                                  ┌─╴Quick start
                                                                  │
                                                                  │
                                                                  │
                                                       ┌─╴Learn╶──┼─╴API reference
                                                       │          │
      Local preview╶──┐                                │          │
                      │                                │          │
                      │                                │          └─╴Example gallery
                      │            ╭────────────────╮  │
  Component library╶──┼─╴Build╶────┤Developer portal├──┤
                      │            ╰────────────────╯  │
                      │                                │            ┌─╴Status history
                      │                                │            │
  Release checklist╶──┘                                │            │
                                                       │            │
                                                       └─╴Operate╶──┼─╴Support guides
                                                                    │
                                                                    │
                                                                    │
                                                                    └─╴Incident reviews


```

</details>

### Billing model

A customer can receive multiple invoices. Each invoice can have multiple payments.

![Billing model](../../docs/examples/billing-model.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/billing-model.mmd)

```text
classDiagram
  direction LR
  class Invoice {
    +int id
    +Money total
    +InvoiceStatus status
    +issue() Receipt
  }
  class Payment {
    +Money amount
    +DateTime paidAt
  }
  class Customer {
    +string email
    +string name
  }
  Customer "1" --> "0..*" Invoice : receives
  Invoice "1" --> "0..*" Payment : settled by
```

[Terminal output](../../docs/examples/billing-model.txt)

```text
 ┌───────────────┐            ┌───────────────────────┐              ┌──────────────────┐
 │ Customer      │            │ Invoice               │              │ Payment          │
 ├───────────────┤1      0..* ├───────────────────────┤1        0..* ├──────────────────┤
 │ +string email ├────────────▶ +int id               ├──────────────▶ +Money amount    │
 │ +string name  │  receives  │ +Money total          │  settled by  │ +DateTime paidAt │
 ├───────────────┤            │ +InvoiceStatus status │              ├──────────────────┤
 │               │            ├───────────────────────┤              │                  │
 └───────────────┘            │ +issue() : Receipt    │              └──────────────────┘
                              └───────────────────────┘

```

</details>

### Release history

A gallery branch joins the main release line with explicit commit labels.

![Release history](../../docs/examples/release-history.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/release-history.mmd)

```text
gitGraph
  commit id: "start"
  commit id: "parser"
  branch feature/gallery
  checkout feature/gallery
  commit id: "examples"
  commit id: "gallery"
  checkout main
  commit id: "fixes"
  merge feature/gallery id: "release"
```

[Terminal output](../../docs/examples/release-history.txt)

```text
            main╶─●───────●───┬────●──────────────┬───◉─╴
                start  parser │  fixes            │release
 feature/gallery╶┄┄┄┄┄┄┄┄┄┄┄┄┄┴────●─────────●────┴┄┄┄┄┄╴
                               examples   gallery

```

</details>

### Support journey

A customer and a support engineer move from a help article to a confirmed resolution.

![Support journey](../../docs/examples/support-journey.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/support-journey.mmd)

```text
journey
  title Support request
  section Ask
    Find help article: 5: Customer
    Start a request: 4: Customer
  section Triage
    Classify issue: 4: Support
    Reproduce problem: 3: Support, Customer
  section Resolve
    Share workaround: 5: Support
    Confirm resolution: 5: Customer
```

[Terminal output](../../docs/examples/support-journey.txt)

```text
 Support request


 ┏━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓      ┏━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓      ┏━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓
 ┃                  Ask                   ┃      ┃                 Triage                 ┃      ┃                Resolve                 ┃
 ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛      ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛      ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛


          5                                                                                               5                       5

                                  4                       4

                                                                                  3





 ╭────────────────╮      ╭────────────────╮      ╭────────────────╮      ╭────────────────╮      ╭────────────────╮      ╭────────────────╮
 │   Find help    │      │    Start a     │      │                │      │   Reproduce    │      │     Share      │      │    Confirm     │
 │    article     │      │    request     │      │ Classify issue │      │    problem     │      │   workaround   │      │   resolution   │
 │    Customer    │      │    Customer    │      │    Support     │      │    Support,    │      │    Support     │      │    Customer    │
 │                │      │                │      │                │      │    Customer    │      │                │      │                │
 ╰────────────────╯      ╰────────────────╯      ╰────────────────╯      ╰────────────────╯      ╰────────────────╯      ╰────────────────╯

```

</details>

### Korean release timeline

Korean labels and an emoji exercise the bundled CJK and emoji fonts.

![Korean release timeline](../../docs/examples/ko-release.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/ko-release.mmd)

```text
timeline
  title 제품 출시 계획 🚀
  section 준비
    1월 : 요구사항 검토
         : 디자인 확정
  section 구현
    2월 : 기능 개발
         : 문서 작성
  section 출시
    3월 : 품질 검증
         : 정식 공개
```

[Terminal output](../../docs/examples/ko-release.txt)

```text
                               제품 출시 계획 🚀

       ┏━━━━━━━━━━━━━━━━┓      ┏━━━━━━━━━━━━━━━━┓      ┏━━━━━━━━━━━━━━━━┓
       ┃      준비      ┃      ┃      구현      ┃      ┃      출시      ┃
       ┗━━━━━━━━━━━━━━━━┛      ┗━━━━━━━━━━━━━━━━┛      ┗━━━━━━━━━━━━━━━━┛



       ╭────────────────╮      ╭────────────────╮      ╭────────────────╮
       │      1월       │      │      2월       │      │      3월       │
       ╰────────┬───────╯      ╰────────┬───────╯      ╰────────┬───────╯
                ┆                       ┆                       ┆
 ╺━━━━━━━━━━━━━━╋━━━━━━━━━━━━━━━━━━━━━━━╋━━━━━━━━━━━━━━━━━━━━━━━╋━━━━━━━━━━━━━━▶
                ┆                       ┆                       ┆
       ┌────────┴───────┐      ┌────────┴───────┐      ┌────────┴───────┐
       │ 요구사항 검토  │      │   기능 개발    │      │   품질 검증    │
       └────────┬───────┘      └────────┬───────┘      └────────┬───────┘
                ┆                       ┆                       ┆
       ┌────────┴───────┐      ┌────────┴───────┐      ┌────────┴───────┐
       │  디자인 확정   │      │   문서 작성    │      │   정식 공개    │
       └────────────────┘      └────────────────┘      └────────────────┘

```

</details>

### Documentation visits

Relative visits to four documentation areas with accessible labels.

![Documentation visits](../../docs/examples/usage-share.svg)

<details>
<summary>Source and terminal output</summary>

[Mermaid source](../../docs/examples/usage-share.mmd)

```text
pie
  title Documentation visits
  "Quick start" : 42
  "API reference" : 27
  "Examples" : 19
  "Guides" : 12
```

[Terminal output](../../docs/examples/usage-share.txt)

```text
                  Documentation visits

                     ⣀⣠⣤⣤⣤⣤⣤⣤⣤⣤⣤⣤⣄⣀
                 ⣀⣤⣶⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣶⣤⣀
             ⢀⣤⣶⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣶⣄⡀
           ⢀⣴⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣦⡀
         ⢀⣴⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣦⡀
        ⢠⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣄
       ⢠⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣆
      ⢠⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣆
     ⢀⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡆
     ⣸⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿    ⣶⣶Quick start (42%)
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡆   ⣿⣿API reference (27%)
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡇   ⣿⣿⡇
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡇   ⣿⣿Examples (19%)
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠃   ⣿⣿Guides (12%)
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡿    ⠿⠿⠇
     ⠸⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠇
      ⠹⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡟
       ⠹⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠟
        ⠙⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠋
         ⠈⠻⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡿⠃
           ⠈⠻⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠿⠋
              ⠙⢿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠟⠁
                ⠉⠛⠿⢿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠿⠛⠉
                     ⠉⠛⠛⠛⠛⠿⠿⠿⠿⠿⠿⠟⠛⠋⠉



```

</details>

</details>

<!-- examples:end -->

## Compared with Mermaid

<!-- comparison:start -->

Each pair uses one source file. Open either SVG at full size, or use the [live gallery](https://gosuda.github.io/elegant-mermaid/gallery/) for a side-by-side view.

| CI pipeline · [Source](../../docs/examples/ci-pipeline.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/ci-pipeline.svg)<br><br>![CI pipeline rendered by elegant-mermaid](../../docs/examples/ci-pipeline.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/ci-pipeline.mermaid.svg)<br><br>![CI pipeline rendered by Mermaid](../../docs/examples/versus/ci-pipeline.mermaid.svg) |

<details>
<summary>Passkey sign-in</summary>

| Passkey sign-in · [Source](../../docs/examples/auth-flow.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/auth-flow.svg)<br><br>![Passkey sign-in rendered by elegant-mermaid](../../docs/examples/auth-flow.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/auth-flow.mermaid.svg)<br><br>![Passkey sign-in rendered by Mermaid](../../docs/examples/versus/auth-flow.mermaid.svg) |

</details>

<details>
<summary>Order lifecycle</summary>

| Order lifecycle · [Source](../../docs/examples/order-state.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/order-state.svg)<br><br>![Order lifecycle rendered by elegant-mermaid](../../docs/examples/order-state.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/order-state.mermaid.svg)<br><br>![Order lifecycle rendered by Mermaid](../../docs/examples/versus/order-state.mermaid.svg) |

</details>

<details>
<summary>Store schema</summary>

| Store schema · [Source](../../docs/examples/store-schema.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/store-schema.svg)<br><br>![Store schema rendered by elegant-mermaid](../../docs/examples/store-schema.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/store-schema.mermaid.svg)<br><br>![Store schema rendered by Mermaid](../../docs/examples/versus/store-schema.mermaid.svg) |

</details>

<details>
<summary>Release plan</summary>

| Release plan · [Source](../../docs/examples/release-plan.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/release-plan.svg)<br><br>![Release plan rendered by elegant-mermaid](../../docs/examples/release-plan.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/release-plan.mermaid.svg)<br><br>![Release plan rendered by Mermaid](../../docs/examples/versus/release-plan.mermaid.svg) |

</details>

<details>
<summary>Developer portal map</summary>

| Developer portal map · [Source](../../docs/examples/team-topics.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/team-topics.svg)<br><br>![Developer portal map rendered by elegant-mermaid](../../docs/examples/team-topics.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/team-topics.mermaid.svg)<br><br>![Developer portal map rendered by Mermaid](../../docs/examples/versus/team-topics.mermaid.svg) |

</details>

<details>
<summary>Billing model</summary>

| Billing model · [Source](../../docs/examples/billing-model.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/billing-model.svg)<br><br>![Billing model rendered by elegant-mermaid](../../docs/examples/billing-model.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/billing-model.mermaid.svg)<br><br>![Billing model rendered by Mermaid](../../docs/examples/versus/billing-model.mermaid.svg) |

</details>

<details>
<summary>Release history</summary>

| Release history · [Source](../../docs/examples/release-history.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/release-history.svg)<br><br>![Release history rendered by elegant-mermaid](../../docs/examples/release-history.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/release-history.mermaid.svg)<br><br>![Release history rendered by Mermaid](../../docs/examples/versus/release-history.mermaid.svg) |

</details>

<details>
<summary>Support journey</summary>

| Support journey · [Source](../../docs/examples/support-journey.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/support-journey.svg)<br><br>![Support journey rendered by elegant-mermaid](../../docs/examples/support-journey.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/support-journey.mermaid.svg)<br><br>![Support journey rendered by Mermaid](../../docs/examples/versus/support-journey.mermaid.svg) |

</details>

<details>
<summary>Korean release timeline</summary>

| Korean release timeline · [Source](../../docs/examples/ko-release.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/ko-release.svg)<br><br>![Korean release timeline rendered by elegant-mermaid](../../docs/examples/ko-release.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/ko-release.mermaid.svg)<br><br>![Korean release timeline rendered by Mermaid](../../docs/examples/versus/ko-release.mermaid.svg) |

</details>

<details>
<summary>Documentation visits</summary>

| Documentation visits · [Source](../../docs/examples/usage-share.mmd) |
|:---|
| [elegant-mermaid](../../docs/examples/usage-share.svg)<br><br>![Documentation visits rendered by elegant-mermaid](../../docs/examples/usage-share.svg) |
| [Mermaid CLI 12.2.0](../../docs/examples/versus/usage-share.mermaid.svg)<br><br>![Documentation visits rendered by Mermaid](../../docs/examples/versus/usage-share.mermaid.svg) |

</details>

<details>
<summary>Render times, SVG sizes and reproducibility</summary>

The native `emd` binary and Mermaid CLI 12.2.0 rendered each source on linux/amd64 (Intel(R) Xeon(R) Gold 6138 CPU @ 2.00GHz; Linux 7.0.0-48-generic). Mermaid used Google Chrome 159.0.8154.107 and Node.js v26.13.1. Its times include the `npx` launcher and package resolution, not just browser rendering.

Times are the median of 5 runs after 2 warm-ups with hyperfine 2.0.0 on this host. The repeat check compares two SVG files byte for byte. [Full measurements](../../docs/examples/versus/measurements.json) include the minimum and maximum times.

[**CI pipeline**](../../docs/examples/ci-pipeline.mmd)

- emd: 234.890 ms · 30219 bytes · identical files
- Mermaid: 3833.117 ms · 201365 bytes · identical files

[**Passkey sign-in**](../../docs/examples/auth-flow.mmd)

- emd: 234.386 ms · 72987 bytes · identical files
- Mermaid: 2713.059 ms · 194274 bytes · identical files

[**Order lifecycle**](../../docs/examples/order-state.mmd)

- emd: 213.563 ms · 34522 bytes · identical files
- Mermaid: 3819.786 ms · 208916 bytes · identical files

[**Store schema**](../../docs/examples/store-schema.mmd)

- emd: 242.018 ms · 87547 bytes · identical files
- Mermaid: 3637.744 ms · 226378 bytes · files differed

[**Release plan**](../../docs/examples/release-plan.mmd)

- emd: 253.994 ms · 124022 bytes · identical files
- Mermaid: 2524.048 ms · 12784 bytes · identical files

[**Developer portal map**](../../docs/examples/team-topics.mmd)

- emd: 229.027 ms · 77106 bytes · identical files
- Mermaid: 3092.848 ms · 39501 bytes · identical files

[**Billing model**](../../docs/examples/billing-model.mmd)

- emd: 243.237 ms · 68713 bytes · identical files
- Mermaid: 3749.706 ms · 194343 bytes · files differed

[**Release history**](../../docs/examples/release-history.mmd)

- emd: 226.716 ms · 33606 bytes · identical files
- Mermaid: 2869.274 ms · 10373 bytes · identical files

[**Support journey**](../../docs/examples/support-journey.mmd)

- emd: 251.731 ms · 94444 bytes · identical files
- Mermaid: 2647.491 ms · 370463 bytes · identical files

[**Korean release timeline**](../../docs/examples/ko-release.mmd)

- emd: 227.657 ms · 42279 bytes · identical files
- Mermaid: 2569.263 ms · 16172 bytes · identical files

[**Documentation visits**](../../docs/examples/usage-share.mmd)

- emd: 223.370 ms · 36520 bytes · identical files
- Mermaid: 2811.407 ms · 4694 bytes · identical files

Run `just versus` to refresh the [reference SVGs](../../docs/examples/versus) and measurements. It requires network access, Node.js, Chrome or Chromium, and Hyperfine. `just gen-check` uses the saved measurements and never runs the benchmark.

The timed commands below use `OUTPUT` for the SVG file and `CONFIG` for the temporary browser configuration.

```sh
hyperfine --warmup 2 --runs 5 -- \
  'bin/emd-go render -e svg --svg-text paths -t elegant-light -o OUTPUT docs/examples/ci-pipeline.mmd'
hyperfine --warmup 2 --runs 5 -- \
  'npx -y @mermaid-js/mermaid-cli@12.2.0 -i docs/examples/ci-pipeline.mmd -o OUTPUT --puppeteerConfigFile CONFIG -b white'
```

</details>

<!-- comparison:end -->

## Quick start

The fastest way to run `emd` is the npm package (GNU/Linux x64 with glibc, Node.js 26 or later):

```sh
npm install --global emd-cli
printf 'flowchart LR\n  A[Write] --> B[Check]\n  B --> C[Render]\n' > demo.mmd
emd check demo.mmd        # no output and exit 0 mean the diagram is valid
emd render demo.mmd -e text
emd render demo.mmd -o demo.svg
```

The published package is version 0.1.0, which is older than this repository: it has no `lint` or `explain` command, no PNG output, and no `--svg-text paths`. For those commands install from source, as the next section shows.

## Install

From a checkout of this repository (Rust 1.99 or later):

```sh
git clone https://github.com/gosuda/elegant-mermaid.git
cd elegant-mermaid
cargo install --path crates/elegant-mermaid-cli --locked
```

This puts `emd` in `~/.cargo/bin`. To build the Go implementation instead, run `go build -o emd ./cmd/emd` in the same folder.

Published packages exist for both registries, each at version 0.1.0 with the limits noted above:

```sh
cargo install emd-cli --locked     # any platform with Rust 1.99 or later
npm install --global emd-cli       # GNU/Linux x64 with glibc, Node.js 26 or later
```

When both are installed, check that `emd` resolves to the source build (`which emd`): if npm's directory comes first on `PATH`, `emd` is still the published 0.1.0 build, and `emd lint` answers `unknown command lint`.

## Usage

Check a whole docs folder and fail CI on warnings:

```sh
emd lint docs/ --deny-warnings --output-format github
```

A problem is reported with its code, position, and a fix when one exists:

```sh
printf 'flowchart LR\n  A[Start --> B\n' | emd check -
# <stdin>:2:4: error[flowchart/unclosed-node-bracket]: node bracket [ is never closed
#   |
# 2 |   A[Start --> B
#   |    ^~~~~~~~~~~~
#   = help: Add the closing bracket that matches the opening bracket.
#   = fix: Add the closing bracket
```

Apply safe fixes in place:

```sh
emd lint --fix demo.mmd
```

In displayed labels, the renderer decodes Mermaid entity codes such as `#quot;`, `#35;`, and `#9829;`, and HTML character references such as `&quot;`, `&#35;`, and `&#x2665;`. A backslash stays in the label, as in Mermaid, except before `*`, `_`, `$`, or `<br>`, where it shows that text literally instead of bold, italic, math, or a line break.

`emd lint` also warns about escaping and pasted-text mistakes: entity codes, backslash escapes, curly quotes, look-alike dashes and arrows, invisible characters, and misspelled headers. It offers a fix only when the fix keeps the meaning of the diagram; `emd explain CODE` describes each rule.

```sh
printf 'flowchart LR\n  A["Paren \\( x"] --> B\n' | emd lint -
# <stdin>:2:12: warning[common/backslash-escape]: backslash before ( does not escape it
#   |
# 2 |   A["Paren \( x"] --> B
#   |            ^~
#   = help: Use an entity code such as #quot;, #40;, #41;, #91;, #93;, #123;, #125;, #124;, #35;, or #59;, or quote the label.
```

Render with a dark theme in ASCII, for terminals without Unicode:

```sh
emd render demo.mmd -e text -t elegant-dark --charset ascii
```

For Arabic or mixed-direction labels, use the default SVG text mode:

```sh
emd render demo.mmd -e svg --svg-text font -o demo.svg
```

The browser joins Arabic letters and orders mixed-direction text. Labels stay selectable. PNG and `--svg-text paths` draw individual glyphs, so Arabic letters can appear disconnected or in the wrong order. For an accessible SVG, add `accTitle:` and `accDescr:` to the Mermaid source.

Watch a diagram while you edit it:

```sh
emd view demo.mmd
```

`emd` has six subcommands:

|Command|What it does|Example|
|---|---|---|
|`render`|Render Mermaid as SVG, PNG, or terminal text|`emd render demo.mmd -o demo.svg`|
|`check`|Check syntax and semantics without changing files|`emd check docs/`|
|`lint`|Check lint rules and optionally apply fixes|`emd lint --fix demo.mmd`|
|`view`|Watch and display a diagram in the terminal|`emd view demo.mmd`|
|`layout`|Print canonical layout data|`emd layout demo.mmd --profile cell`|
|`explain`|Explain a diagnostic code|`emd explain flowchart/unexpected-token`|

Main `render` options:

- `-o OUTPUT` sets the output file. For a single diagram without `-e`, use a `.svg`, `.png`, or `.txt` extension.
- `-e svg|png|text` sets the format and overrides the file extension.
- `-t THEME` picks a theme. The default is `elegant-light`. Text output uses `elegant-dark` when `COLORFGBG` reports background 0 through 6 or 8.
- `-s SCALE` sets PNG pixels per CSS pixel, from 1 to 8. The default is 2.
- `--charset unicode|ascii` selects the terminal character set. `--color auto|always|never` controls color in terminal text and text diagnostics.

Run `emd COMMAND --help` for every option and its default. The full contract is in [`spec/cli.md`](../../spec/cli.md).

## Configuration

- Diagram config: `emd` reads Mermaid frontmatter `config` and `%%{init}%%` directives. `emd render -c FILE` adds config text from a file.
- Icons: `emd render --icon-pack FILE` loads an Iconify JSON icon pack. Repeat the option to load more packs.
- Lint rules: `emd lint` uses the first `emd.json` it finds, walking up from each input file's folder. `--lint-config FILE` names a file, and `--no-config` ignores config files.

The config keys are described in [`spec/config.md`](../../spec/config.md) and the lint rules in [`spec/lint.md`](../../spec/lint.md).

For a dense treemap, open **Inspect** below the SVG in the [playground](https://gosuda.github.io/elegant-mermaid/). Search by name to read the full label and value. **Previous** and **Next** move between matches, including items too small to draw.

For an export, give the layout more space. For example, set `nodeWidth: 192`, `nodeHeight: 100`, and `padding: 2` under `config.treemap` in the diagram’s frontmatter for a 1920 × 1000 canvas. Increasing the PNG scale alone does not make room for more labels.

## Libraries

Go, from a checkout of this repository next to your module:

```sh
go mod edit -require=github.com/gosuda/elegant-mermaid@v0.0.0 \
  -replace=github.com/gosuda/elegant-mermaid=../elegant-mermaid
```

```go
package main

import (
	"context"
	"fmt"
	"log"

	mermaid "github.com/gosuda/elegant-mermaid"
)

func main() {
	src := []byte("pie\n  \"Go\" : 2\n  \"Rust\" : 3\n")
	text, err := mermaid.RenderTextSource(context.Background(), src, mermaid.TextOptions{})
	if err != nil {
		log.Fatal(err)
	}
	fmt.Print(string(text))
}
```

The Go package imports only the standard library. `RenderSVGSource` returns SVG the same way.

Rust:

```sh
cargo add elegant-mermaid
```

```rust
use elegant_mermaid::{RenderError, TextOptions, render_text_str};

fn main() -> Result<(), RenderError> {
    let text = render_text_str("flowchart LR\n  A --> B\n", &TextOptions::default())?;
    print!("{text}");
    Ok(())
}
```

The crate forbids `unsafe` code and builds for `wasm32-unknown-unknown`.

Node.js (GNU/Linux x64 with glibc, Node.js 26 or later):

```sh
npm install elegant-mermaid
```

```js
import { renderSvg, renderText } from "elegant-mermaid";

const svg = await renderSvg("flowchart LR\n  A --> B\n");
```

For the Go and Rust APIs, see [`spec/library-surface.md`](../../spec/library-surface.md).

## Use it in a web page

The browser package in [`web/`](../../web) runs the Rust engine as WebAssembly in the browser. Add one script tag, and it renders each `pre.mermaid`, `div.mermaid`, and `code.language-mermaid` block of the page as SVG. If your page uses mermaid.js for `pre.mermaid` or `div.mermaid`, replace its script tag:

```html
<script type="module" src="https://gosuda.github.io/elegant-mermaid/web/auto.js"></script>

<pre class="mermaid">
flowchart LR
  A[Write] --> B[Render]
</pre>
```

The script also renders blocks that the page adds later, and renders a block again when its text changes. A block with an error shows its diagnostics in place of the diagram. The default theme follows the light or dark setting of the reader. The script checks each option on the block first, then on the script tag. For a `code.language-mermaid` block that is the only element in a `pre`, it checks the parent `pre` between those two steps. Options include `data-emd-theme`, `data-emd-format="text"`, `data-emd-charset`, `data-emd-background`, and `data-emd-max-width`. With `data-emd-worker="false"` on the script tag, the engine runs on the main thread instead of in a Web Worker. The [live example](https://gosuda.github.io/elegant-mermaid/live) shows each case.

To call the engine from your own code, import the ES module from the same folder:

```js
import { init, render, fix } from "https://gosuda.github.io/elegant-mermaid/web/index.js";

await init(); // a Web Worker; init({ worker: false }) runs on the main thread and answers synchronously
const { ok, svg, diagnostics } = await render("flowchart LR\n  A --> B\n");
const { text } = await render("flowchart LR\n  A --> B\n", { format: "text", charset: "ascii" });
const { source, applied } = await fix("flowchart LR\n  A -> B\n");
```

The browser uses the Rust engine. To compare results, pass the same rendering options to the CLI and select JSON for diagnostics. To pin a version, run `just web-package` and host `web/dist` yourself. The package is not on npm yet; [`web/README.md`](../../web/README.md) lists the options and results.

## Diagram kinds

The registry in [`spec/data/kinds.json`](../../spec/data/kinds.json) defines these kind IDs:

<!-- kinds:start -->
- `flowchart`
- `swimlane`
- `agentflow`
- `class`
- `state`
- `er`
- `requirement`
- `usecase`
- `c4`
- `sequence`
- `block`
- `architecture`
- `kanban`
- `packet`
- `mindmap`
- `treeview`
- `ishikawa`
- `gitgraph`
- `eventmodeling`
- `timeline`
- `journey`
- `gantt`
- `xychart`
- `quadrant`
- `treemap`
- `wardley`
- `pie`
- `radar`
- `sankey`
- `venn`
- `cynefin`
- `railroad`
- `info`
<!-- kinds:end -->

## Contributing

Open an issue or a pull request on [GitHub](https://github.com/gosuda/elegant-mermaid). Before pushing, run `just gen-check`, `just go-check`, `just rust-check`, `just build`, and `just parity`. The GitHub Actions CI job runs for fork pull requests, merge groups, and manual dispatches.

You need:

- Go, at the toolchain version in [`go.mod`](../../go.mod).
- Rust, at the version in [`rust-toolchain.toml`](../../rust-toolchain.toml). `rustup` installs it on first use.
- [just](https://github.com/casey/just).
- For the full gate: Lean 4 through `elan` (version in [`proofs/lean-toolchain`](../../proofs/lean-toolchain)), Java and `.tools/tla2tools.jar` for the TLA+ model check, and `jaq`, Node.js, and pnpm for the upstream oracle. The WebAssembly parity check also needs the `wasm32-unknown-unknown` target (`rustup target add wasm32-unknown-unknown`) with `wasm-bindgen` 0.2.130 as pinned in `verify.yml`, and the end-to-end tests need the playground packages (`pnpm --dir playground install --frozen-lockfile`) plus a Playwright browser (`pnpm --dir playground exec playwright install chromium`) or a system browser through `PLAYWRIGHT_CHANNEL`.

Build and test:

```sh
just build        # bin/emd-go and bin/emd-rs
just go-check     # Go format, vet, lint, race tests, vulnerability check
just rust-check   # Rust format, clippy, tests, cargo-deny, docs
just parity       # Go and Rust output must match byte for byte
just verify       # every gate, including Lean proofs and the oracle
```

Generated files come from `tools/specgen`. Edit the sources under [`spec/`](../../spec), then run `just gen`. `just gen-check` fails when a generated file is stale. Maintainer rules and file ownership are in [`AGENTS.md`](../../AGENTS.md).

The separate `just versus` recipe regenerates the official Mermaid references and host-specific measurements under `docs/examples/versus/`. It needs Node.js, Chrome or Chromium, Hyperfine, and network access. It never runs during `gen` or `gen-check`.

## License

Apache-2.0. See [`LICENSE`](LICENSE). The bundled Inter and Noto fonts are under OFL-1.1 and the Unicode data under Unicode-3.0; [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) lists every bundled work.
