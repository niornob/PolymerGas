# B.1 · Dual incidence identities

All three differential identities for the degree-reversing maps.

**Scope.** Oriented matrix data over a commutative ring with dual cell equivalences and signed incidence compatibility.

[Proof](../PolymerGas/Geometry/Dual.lean#L105) · [Audit](../audit/StageA.lean) · [Definitions](../docs/statements.txt#L248) · [Comparison notes](../docs/STATEMENT-REVIEW.md) · [All results](../RESULTS.md)

[Companion draft, page 36](../paper/draft.pdf#page=36) · TeX label `prop:intertwine` in `draft-sections.tex`, line 3405.

## Check it in Lean

```lean
import PolymerGas
#check PolymerGas.Dual.intertwine
#print axioms PolymerGas.Dual.intertwine
```

## Lean output

```text
PolymerGas.Dual.intertwine {R : Type} [CommRing R] {X : PolymerGas.Cellular R} (Y : PolymerGas.Dual X) (p : ℤ) :
  (∀ (x : Y.Col p), (X.d p) ((Y.vartheta p) x) = (Y.vartheta (p + 1)) ((Y.boundary p) x)) ∧
    (∀ (x : Y.Col (p + 1)), (Y.vartheta p) ((Y.d p) x) = (X.bd p).mulVecLin ((Y.vartheta (p + 1)) x)) ∧
      ∀ (x : Y.Col p), (X.d p) ((Y.vartheta p) x) = (Y.vartheta (p + 1)) ((Y.bd p).mulVecLin x)
'PolymerGas.Dual.intertwine' depends on axioms: [propext, Classical.choice, Quot.sound]
```
