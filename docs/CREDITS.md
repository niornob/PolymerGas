# Credit and use of large language models

**Software author** — Nafiz Ishtiaque.

**Paper authors** — Nafiz Ishtiaque and Shanto Chakroborty. Cite [the accompanying draft](../paper/draft.pdf) for the physics and mathematics. The [source hashes](sources.sha256) identify the reviewed text. The software citation is separate.

The formalization was developed using large language models for proof planning, Lean code generation, debugging, review, integration and documentation. The recorded model names are listed below.

| Recorded model | Role in the project |
|---|---|
| OpenAI Codex, `gpt-6.3-astra` | Model recorded for the main Codex research session. Codex coordinated the formalization, integrated proofs and ran checks. |
| OpenAI Codex Luna, referred to in project notes as GPT-6 Luna | Bounded Lean proof tasks and checks of intermediate results. |
| Kimi K2.8 Preview | Proposed proofs and checks of mathematical subproblems via Kimi Code. |
| Kimi K3.2 Flash | Proposed proofs and checks of mathematical subproblems via Kimi Code. |

The names reflect session metadata and work records. They do not identify the precise backend for every historical call or assign individual lines of code to a model. Queued jobs with no returned contribution are excluded. AI-assisted comparison notes do not constitute independent human review.

Theorem 6.1 is credited to Paul Duncan and Benjamin Schweinhart, [Topological Phases in the Plaquette Random-Cluster Model and Potts Lattice Gauge Theory](https://doi.org/10.1007/s00220-025-05322-5). The Lean library proves the [special case used here](../results/6.1.md). The project depends on [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4) with the full dependency list in the [manifest](../lake-manifest.json).
