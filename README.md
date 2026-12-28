# PolymerGas

**Lean 4 proofs for finite-temperature ℤ_N homological quantum codes**

Can weak local fields leave thermal topological order intact? Can a spatial twist detect a phase transition when the fields vanish? This library develops the exact spacetime polymer gas, controls its low-activity regime and proves the two off-critical probability limits needed for the twist calculation.

**Release candidate.** The project uses Lean 4.27.0 and a pinned Mathlib revision. The checks below use Lean's own kernel. The correspondence with the physics paper remains a separate review question. No external-kernel result is claimed.

[Read the draft](paper/draft.pdf) · [All 18 results](RESULTS.md) · [Paper comparison](docs/STATEMENT-REVIEW.md) · [Verification guide](docs/VERIFICATION.md) · [Software credit and AI use](docs/CREDITS.md)

## Where to start

| Question | Result | Scope to check first |
|---|---|---|
| How does the trace become a gas of defects? | [2.2](results/2.2.md), [3.1](results/3.1.md), [3.2](results/3.2.md), [3.3](results/3.3.md) | Local normalizers for the reduced formula. Prime modulus for sector reconstruction. |
| Where is the pressure analytic? | [4.3](results/4.3.md) | Definition 4.2 specifies the allowed regimes. The spatial limits use periodic data. |
| Which thermal states resist preparation by local circuits? | [4.4](results/4.4.md) | Both defect species are extended. The circuit range divided by the side length tends to zero. |
| Does the proof assume Duncan–Schweinhart? | [6.1](results/6.1.md) | Lean proves the needed specialization for odd prime N and fixed interior probability strictly away from the self-dual value. |
| What follows for twists and Wilson observables? | [6.2](results/6.2.md), [6.3](results/6.3.md) | Use the declarations ending in `_of_odd_prime`. These apply the proof of 6.1 internally. |

The register covers 16 primary statements, Corollary B.2 and the cited specialization of Theorem 6.1. The discussion, the critical twist average and the matching-field obstruction in Appendix E are outside this claim.

## Check the proofs

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer. In a clean checkout of the chosen revision, run

```sh
lake exe cache get
python3 -I -S -X utf8 verify.py --full
```

Use `python` on Windows if appropriate. The first command downloads prebuilt dependencies and is optional. Omit `--full` for a shorter run that still builds the entire library, audits its axioms, checks the 18 statements and replays the proof declarations. Read [the verification guide](docs/VERIFICATION.md) for expected outputs, trust assumptions and direct Lean commands.

After the build, open a new Lean file and try

```lean
import PolymerGas

#check PolymerGas.Gauge.duncan_schweinhart
#print PolymerGas.Gauge.MiddleInput
#print axioms PolymerGas.Gauge.duncan_schweinhart
```

The first command after the import shows the result. The second opens the two limits bundled inside its conclusion. The last lists the foundational axioms. An assumption like “N is prime” is part of the statement and appears separately from that list.

## Find and reuse a result

- [Numbered results as JSON](results.json) includes each printed theorem type, mathematical scope, manuscript anchor, proof location and axiom report. [Printed types and selected definitions](docs/statements.txt) can be read without installing Lean.
- [Theorem index as JSON Lines](theorems.jsonl) gives one record for each public theorem or lemma recognized by the source index. [The register](PLAN.md) links the 18 results to their audits.
- [Reusable lemmas](docs/REUSE.md) covers the Lie–Trotter product formula, the Kotecký–Preiss cluster expansion, Boolean influence inequalities, finite Fourier duality and Weyl uncertainty.

## Credit and citation

**Software** by Nafiz Ishtiaque. The formalization was developed with large language models. [Credits](docs/CREDITS.md) lists recorded model names and roles. Cite the checked software revision using [CITATION.cff](CITATION.cff).

**Paper** by Nafiz Ishtiaque and Shanto Chakroborty, *An exact spacetime polymer gas for finite-temperature ℤ_N homological quantum codes*. Use the [companion draft](paper/draft.pdf) dated 29 December 2026 for theorem numbering and statements. See the [source fingerprints](docs/sources.sha256).

The software and accompanying documentation are distributed under [Apache 2.0](LICENSE). The [manuscript](paper/README.md) is excluded. Third-party dependencies retain their own licenses.
