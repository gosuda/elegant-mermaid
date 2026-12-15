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

Each example shows its SVG image. The Mermaid source and the terminal text sit inside collapsible blocks. Open the [live gallery](https://gosuda.github.io/elegant-mermaid/gallery/) to compare every example with the official Mermaid CLI, or change a diagram in the [playground](https://gosuda.github.io/elegant-mermaid/).

### CI pipeline

A commit moves through tests, build, security scanning, and staging.

![CI pipeline](../../docs/examples/ci-pipeline.svg)

<details>
<summary>Mermaid source</summary>

```mermaid
flowchart LR
  commit[Push commit] --> test[Run tests]
  test -->|pass| build[Build release]
  test -->|fail| report[Report failure]
  build --> scan[Scan artifacts]
  scan --> deploy[Deploy to staging]
```

</details>

<details>
<summary>Terminal output</summary>

```text
                                 ┌──────┐ ┌───────────────┐    ┌────────────────┐   ┌───────────────────┐
                                 │ pass └─▶ Build release ├────▶ Scan artifacts ├───▶ Deploy to staging │
 ┌─────────────┐   ┌───────────┐ │        └───────────────┘    └────────────────┘   └───────────────────┘
 │ Push commit ├───▶ Run tests ├─┘
 └─────────────┘   └───────────┴────────┐ ┌────────────────┐
                                   fail └─▶ Report failure │
                                          └────────────────┘

```

</details>

### Passkey sign-in

A user, an application, and an authentication service complete a passkey challenge.

![Passkey sign-in](../../docs/examples/auth-flow.svg)

<details>
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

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

### Order lifecycle

An order moves from draft to delivery, with payment expiry leading to cancellation.

![Order lifecycle](../../docs/examples/order-state.svg)

<details>
<summary>Mermaid source</summary>

```mermaid
stateDiagram-v2
  [*] --> Draft
  Draft --> Pending: Submit order
  Pending --> Paid: Payment succeeds
  Pending --> Cancelled: Payment expires
  Paid --> Packed: Warehouse picks items
  Packed --> Shipped: Carrier collects
  Shipped --> Delivered: Customer receives
  Delivered --> [*]
  Cancelled --> [*]
```

</details>

<details>
<summary>Terminal output</summary>

```text
                     ●
                     │
                     │
                     │
                 ┌───▼───┐
                 │ Draft │
                 └───┬───┘
                     │
               ┌─────┘
               │
               │Submit order
               │
               └─────┐
                     │
                ┌────▼────┐
                │ Pending │
                └──┬───┬──┘
                   │   │
    ┌──────────────┘  ┌┘
    │                 │
    │Payment succeeds │Payment expires
    │                 │
    └───────┐         └───────┐
            │                 │
        ┌───▼──┐        ┌─────▼─────┐
        │ Paid │        │ Cancelled │
        └───┬──┘        └─────┬─────┘
            │                 │
 ┌──────────┘                 │
 │                            │
 │Warehouse picks items       │
 │                            │
 └──────────┐                 │
            │                 │
       ┌────▼───┐             │
       │ Packed │             │
       └────┬───┘             │
            │                 │
    ┌───────┘                 │
    │                         │
    │Carrier collects         │
    │                         │
    └───────┐                 │
            │                 │
       ┌────▼────┐            │
       │ Shipped │            │
       └────┬────┘            │
            │                 │
   ┌────────┘                 │
   │                          │
   │Customer receives         │
   │                          │
   └────────┐                 │
            │                 │
      ┌─────▼─────┐           │
      │ Delivered │           │
      └─────┬─────┘           │
            │                 │
            │        ┌────────┘
            └────────┤
                     │
                     │
                     ◉

```

</details>

### Store schema

Customers, orders, line items, and products with keys and cardinalities.

![Store schema](../../docs/examples/store-schema.svg)

<details>
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

```text
    ┌───────────────────┐
    │     CUSTOMER      │
    ├────────┬──────┬───┤
    │ int    │id    │PK │
    │ string │email │UK │
    │ string │name  │   │
    └────────┴*─────┴───┘
              │
           ┌──┘
           │
           │places
           │
           └──┐
              │
 ┌────────────1────────────┐ ┌────────────────────┐
 │          ORDER          │ │      PRODUCT       │
 ├────────┬────────────┬───┤ ├─────────┬──────┬───┤
 │ int    │id          │PK │ │ int     │id    │PK │
 │ int    │customer_id │FK │ │ string  │sku   │UK │
 │ string │status      │   │ │ decimal │price │   │
 └────────┴───+────────┴───┘ └─────────┴*─────┴───┘
              │                         │
          ┌───┘                    ┌────┘
          │                        │
          │contains                │describes
          │                        │
          └────────────┐       ┌───┘
                       │       │
                ┌──────1───────1──────┐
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
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

```text
                                                                   Release 2.4 plan



 Prepare


          ┌────────────────┐ Scope review
          └────────────────┘

                           ┌─────────────────────────────┐ API design
                           └─────────────────────────────┘

 Build


                                                         ┌────────────────────────────────────────────────────────────┐ Implementation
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
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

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

Customers receive invoices and invoices are settled by payments.

![Billing model](../../docs/examples/billing-model.svg)

<details>
<summary>Mermaid source</summary>

```mermaid
classDiagram
  class Invoice {
    +int id
    +Money total
    +InvoiceStatus status
    +issue() Receipt
  }
  class Payment {
    +Money amount
    +paidAt DateTime
  }
  class Customer {
    +string email
    +string name
  }
  Customer "1" --> "0..*" Invoice : receives
  Invoice "1" --> "0..*" Payment : settled by
```

</details>

<details>
<summary>Terminal output</summary>

```text
     ┌───────────────┐
     │ Customer      │
     ├───────────────┤
     │ +string email │
     │ +string name  │
     ├───────────────┤
     │               │
     └───────┬───────┘
             │
         ┌───┘
         │
         │receives
         │
         └───┐
             │
 ┌───────────▼───────────┐
 │ Invoice               │
 ├───────────────────────┤
 │ +int id               │
 │ +Money total          │
 │ +InvoiceStatus status │
 ├───────────────────────┤
 │ +issue() : Receipt    │
 └───────────┬───────────┘
             │
        ┌────┘
        │
        │settled by
        │
        └────┐
             │
   ┌─────────▼────────┐
   │ Payment          │
   ├──────────────────┤
   │ +Money amount    │
   │ +paidAt DateTime │
   ├──────────────────┤
   │                  │
   └──────────────────┘

```

</details>

### Release history

A gallery branch joins the main release line with explicit commit labels.

![Release history](../../docs/examples/release-history.svg)

<details>
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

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
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

```text
 Support request


 ┏━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓      ┏━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓      ┏━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┓
 ┃                  Ask                   ┃      ┃                 Triage                 ┃      ┃                Resolve                 ┃
 ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛      ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛      ┗━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━┛


          ○                                                                                               ○                       ○

                                  ○                       ○

                                                                                  ○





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
<summary>Mermaid source</summary>

```mermaid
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

</details>

<details>
<summary>Terminal output</summary>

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
<summary>Mermaid source</summary>

```mermaid
pie
  title Documentation visits
  "Quick start" : 42
  "API reference" : 27
  "Examples" : 19
  "Guides" : 12
```

</details>

<details>
<summary>Terminal output</summary>

```text
                  Documentation visits

                     ⣀⣠⣤⣤⣤⣤⣤⣤⣤⣤⣤⣤⣄⣀
                 ⣀⣤⣶⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣶⣤⣀
             ⢀⣤⣶⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣶⣄⡀
           ⢀⣴⣿⣿⣿⣿⣿⣿⣿12%⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣦⡀
         ⢀⣴⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣦⡀
        ⢠⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣄
       ⢠⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣆
      ⢠⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣆
     ⢀⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡆
     ⣸⣿⣿⣿⣿19%⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿42%⣿⣿⣿⣿⣿    ⣶⣶Quick start
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡆   ⣿⣿API reference
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡇   ⣿⣿⡇
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡇   ⣿⣿Examples
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠃   ⣿⣿Guides
     ⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡿    ⠿⠿⠇
     ⠸⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠇
      ⠹⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡟
       ⠹⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠟
        ⠙⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠋
         ⠈⠻⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿27%⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⡿⠃
           ⠈⠻⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠿⠋
              ⠙⢿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠟⠁
                ⠉⠛⠿⢿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⠿⠛⠉
                     ⠉⠛⠛⠛⠛⠿⠿⠿⠿⠿⠿⠟⠛⠋⠉



```

</details>

<!-- examples:end -->

## Compared with Mermaid

<!-- comparison:start -->

The official Mermaid CLI 12.2.0 and `emd` rendered the same sources on linux/amd64 (Intel(R) Xeon(R) Gold 6138 CPU @ 2.00GHz; Linux 7.0.0-44-generic) with Google Chrome 158.0.8127.107 and Node.js v26.14.0. The reference outputs and measurements are in [`docs/examples/versus`](../../docs/examples/versus). Mermaid needs Node.js and Chromium at render time; `emd` needs its single native binary.

Mermaid times include the npx launcher and its package resolution check. They measure that command end to end, not an isolated browser render.

Each time below is the median wall-clock time of 5 renders after 2 warm-up runs, measured with hyperfine 2.0.0 on one host. SVG sizes are bytes. Deterministic means two runs produced identical files. These measurements describe this host, not every machine.

| Example | emd median (ms) | Mermaid median (ms) | emd SVG bytes | Mermaid SVG bytes | emd deterministic | Mermaid deterministic |
|---|---:|---:|---:|---:|:---:|:---:|
| CI pipeline | 222.266 | 3636.996 | 41127 | 201390 | yes | yes |
| Passkey sign-in | 227.208 | 2567.768 | 72987 | 194274 | yes | yes |
| Order lifecycle | 247.845 | 3560.313 | 73907 | 211399 | yes | yes |
| Store schema | 228.404 | 3593.459 | 87879 | 226376 | yes | no |
| Release plan | 252.815 | 2629.688 | 128587 | 12784 | yes | yes |
| Developer portal map | 247.914 | 2937.823 | 77106 | 39501 | yes | yes |
| Billing model | 264.749 | 3508.384 | 70690 | 194302 | yes | no |
| Release history | 224.371 | 2901.790 | 33606 | 10373 | yes | yes |
| Support journey | 242.595 | 2969.769 | 94269 | 370463 | yes | yes |
| Korean release timeline | 275.530 | 3518.510 | 42279 | 16172 | yes | yes |
| Documentation visits | 279.809 | 3301.253 | 36520 | 4694 | yes | yes |

The [live gallery](https://gosuda.github.io/elegant-mermaid/gallery/) shows every example beside its Mermaid reference. Four pairs are below.

### CI pipeline

| elegant-mermaid | Mermaid |
|---|---|
| ![CI pipeline rendered by elegant-mermaid](../../docs/examples/ci-pipeline.svg) | ![CI pipeline rendered by Mermaid](../../docs/examples/versus/ci-pipeline.mermaid.svg) |

### Passkey sign-in

| elegant-mermaid | Mermaid |
|---|---|
| ![Passkey sign-in rendered by elegant-mermaid](../../docs/examples/auth-flow.svg) | ![Passkey sign-in rendered by Mermaid](../../docs/examples/versus/auth-flow.mermaid.svg) |

### Release plan

| elegant-mermaid | Mermaid |
|---|---|
| ![Release plan rendered by elegant-mermaid](../../docs/examples/release-plan.svg) | ![Release plan rendered by Mermaid](../../docs/examples/versus/release-plan.mermaid.svg) |

### Korean release timeline

| elegant-mermaid | Mermaid |
|---|---|
| ![Korean release timeline rendered by elegant-mermaid](../../docs/examples/ko-release.svg) | ![Korean release timeline rendered by Mermaid](../../docs/examples/versus/ko-release.mermaid.svg) |

Run `just versus` to repeat the comparison. It renders every example twice with each renderer, records the pinned Mermaid CLI version and host toolchain, and uses these commands for the timed runs:

```sh
hyperfine --warmup 2 --runs 5 -- \
  'bin/emd-go render -e svg --svg-text paths -t elegant-light -o OUTPUT docs/examples/ci-pipeline.mmd'
hyperfine --warmup 2 --runs 5 -- \
  'npx -y @mermaid-js/mermaid-cli@12.2.0 -i docs/examples/ci-pipeline.mmd -o OUTPUT --puppeteerConfigFile CONFIG -b white'
```

The comparison needs network access, Node.js, Chrome or Chromium, and Hyperfine. It is separate from `gen-check` and from the deterministic build.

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
