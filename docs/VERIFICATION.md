# Verifying PolymerGas

## Start with a clean directory

Use Git, [Elan](https://github.com/leanprover/elan) with Lake available on PATH, and Python 3.10 or newer. Select the commit or release you intend to review. Check its origin independently. Work in a fresh checkout or unpack the source archive in an empty directory. The default run will use existing local build products if they are present. Like other software builds, this runs code. Use an isolated machine or container with no secrets for an unfamiliar repository.

Run the following from the package root. On Windows the command may be named `python`. The first command is an optional download of prebuilt dependencies. It saves time while retaining trust in the dependency cache. Omit it if you are rebuilding dependencies locally. The pinned toolchain and external source packages must be available in either case.

```sh
lake exe cache get
python3 -I -S -X utf8 verify.py --full
```

The full run ends with `Passed the full same-kernel checks.` Any failed check stops the script. For a shorter check, omit `--full`. For a quick look at the inventory without Lean, use `--inventory-only`. The last mode compares stored files only.

The full driver explicitly asks Lake to build `Mathlib.Analysis.Complex.ExponentialBounds` and `Mathlib.Algebra.Field.ZMod` for the individual audit files. These imports can be missed by a cache restricted to the main library. The hosted workflow gathers Mathlib imports from all three source directories.

## What is checked?

1. [SHA256SUMS](../SHA256SUMS) fixes the distributed files. A digest in the same archive detects drift. Authenticate the archive or commit separately. The [source checker](../tools/check.py) follows this repository’s import and naming conventions. It checks coverage, theorem links, the two original implications, and the separate proof of 6.1. It is a text indexer.
2. `lake --wfail --no-cache build` builds the [public import](../PolymerGas.lean). The release fixes [Lean 4.27.0](../lean-toolchain), [Mathlib](../lakefile.toml) at `a3a10db0e9d66acbebf76c5e6a135066525ac900` and [all nine external packages](../lake-manifest.json). The script checks their Git revisions and tracked files. A fresh checkout avoids stale artifacts. Never run `lake update` to reproduce this snapshot.
3. [AuditLibrary](../tools/AuditLibrary.lean) walks the dependencies of every project constant entry. It rejects project axioms, unsafe declarations and dependencies on any axiom outside the three listed below. This includes private and generated entries. A placeholder proof would ordinarily introduce `sorryAx` and fail. Compiled decisions that introduce a trust axiom would fail too.
4. [Statements](../tools/Statements.lean) checks the 18 named results and prints key definitions. Its output must match [the saved transcript](statements.txt), including the types and axiom reports in [results.json](../results.json). This detects drift in the displayed text. A pretty-printer can hide implicit arguments. The source and meanings of the definitions still need review. [Examples](../tools/Examples.lean) checks the transpose convention in B.1 and the particular block order in 4.3(ii).
5. [Replay](../tools/Replay.lean) starts with an environment containing only the external imports. It passes the project declarations, in module order, to Lean 4.27’s `Environment.replay`. The same kernel checks their dependencies and reconstructs the inductive types, including checks on generated constructors and recursors. The script verifies the expected inventory. It retains the checked kernel state between modules and clears the per-module name table so distinct private declarations can share a short name.
6. [Scope](../audit/Scope.lean) proves the fixed-probability version of 6.1 and tests other mathematical conventions. The full run includes it among all 58 [audit files](../audit). It validates 3,156 reports and compares their names and axiom lists with [the complete source index](../theorems.jsonl). This includes all 3,146 public theorem and lemma names recognized by the source conventions. Some reports concern audit-only results or repeat a declaration. In the shorter run only Scope is run from this directory.

## Counts and logical inputs

The library has 978 source modules and a root import. The library audit covers **8,944 constant entries**. Separate kernel replay covers **8,940 entries**, including 108 additional theorem copies. When separate modules generate proofs with the same name, replay checks their universe parameters and types agree and checks the extra proof under a fresh name. It rejects duplicate non-theorems. Four compiler helpers named `_unsafe_rec` for `Gauge.firstOr`, `Cluster.treeCoeff`, `Percolation.sample` and `Percolation.path` are partial. Lean excludes partial definitions from proof replay. The script allows only those four, omits them from the checking environment and rechecks the logical definitions and proofs without them. The library audit includes all four.

The three foundational dependencies of each numbered theorem are **propositional extensionality** (`propext`, equivalent propositions are equal), **classical choice** (`Classical.choice`, one may choose an element of a nonempty type) and **quotient soundness** (`Quot.sound`, related representatives have equal quotient classes). These are standard Lean principles. An axiom list does not show mathematical hypotheses. Those are in each theorem type, sometimes within definitions and structures.

## What remains a matter of trust?

- Read the [comparison notes](STATEMENT-REVIEW.md) alongside the [bundled draft](../paper/draft.pdf). Check the actual definitions, signs, measurements, quantifier order and scope of limits. The package does not certify the informal interpretation of arbitrary topological cellulations as signed matrix data. It constructs the cubical cases internally.
- To require a match of the original TeX sources in addition to the bundled PDF, place just the eight TeX sources in a sibling directory named `revision` and add `--require-paper`. The script verifies their raw byte [hashes](sources.sha256) and 18 labels. A present sibling directory is always checked. With the files absent the ordinary run reports a standalone checkout. The hashes identify the draft and cannot establish mathematical equivalence. The PDF has its own SHA-256 entry in the release inventory. The bibliography source is separate.
- This release uses the selected Lean distribution, the pinned external library environment and its build infrastructure. Repeating the check with the same kernel tests reproducibility. No independently authored challenge, external-kernel verification, or independent human sign-off is claimed. See [Lean’s validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Direct inspection without the Python driver

```sh
lake --wfail --no-cache build
lake env lean -DwarningAsError=true tools/AuditLibrary.lean
lake env lean -DwarningAsError=true tools/Statements.lean
lake env lean -DwarningAsError=true tools/Examples.lean
lake env lean -DwarningAsError=true audit/Scope.lean
lake env lean -DwarningAsError=true --run tools/Replay.lean
```

The commands above let a reviewer inspect the checks directly. The Python driver also compares the frozen records and offers all individual audits.
