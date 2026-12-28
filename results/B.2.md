# B.2 · Isomorphism of complexes

Degreewise equivalences commute with the differentials.

**Scope.** The same dual cellular data as B.1. The theorem states both differential identities for the degreewise equivalences.

[Proof](../PolymerGas/Geometry/Dual.lean#L118) · [Audit](../audit/StageA.lean) · [Definitions](../docs/statements.txt#L248) · [Comparison notes](../docs/STATEMENT-REVIEW.md) · [All results](../RESULTS.md)

[Companion draft, page 36](../paper/draft.pdf#page=36) · TeX label `cor:complexIso` in `draft-sections.tex`, line 3437.

## Check it in Lean

```lean
import PolymerGas
#check PolymerGas.Dual.complexIso
#print axioms PolymerGas.Dual.complexIso
```

## Lean output

```text
PolymerGas.Dual.complexIso {R : Type} [CommRing R] {X : PolymerGas.Cellular R} (Y : PolymerGas.Dual X) :
  (∀ (p : ℤ) (x : Y.Col p), (X.d p) ((Y.vartheta p) x) = (Y.vartheta (p + 1)) ((Y.boundary p) x)) ∧
    ∀ (p : ℤ) (f : X.Col p), (Y.boundary p) ((Y.vartheta p).symm f) = (Y.vartheta (p + 1)).symm ((X.d p) f)
'PolymerGas.Dual.complexIso' depends on axioms: [propext, Classical.choice, Quot.sound]
```
