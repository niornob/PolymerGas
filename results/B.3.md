# B.3 · Choice of linking form

At fixed fillings the change descends to homology. Both-boundary linking is canonical for every N.

**Scope.** The two-boundary value is canonical over a commutative ring. The comparison of extensions fixes the fillings and quantifies over the indicated choices of sections and bilinear forms.

[Proof](../PolymerGas/Geometry/Linking.lean#L125) · [Audit](../audit/StageA.lean) · [Definitions](../docs/statements.txt#L248) · [Comparison notes](../docs/STATEMENT-REVIEW.md) · [All results](../RESULTS.md)

[Companion draft, page 37](../paper/draft.pdf#page=37) · TeX label `prop:choice-dependence` in `draft-sections.tex`, line 3592.

## Check it in Lean

```lean
import PolymerGas
#check PolymerGas.Dual.linking
#print axioms PolymerGas.Dual.linking
```

## Lean output

```text
PolymerGas.Dual.linking {R : Type} [CommRing R] {X : PolymerGas.Cellular R} (Y : PolymerGas.Dual X) (p : ℤ) :
  let A := Y.presentation p;
  let B := X.presentation p;
  have P := Y.intersections p;
  (∀ (a : ↥A.B) (b : ↥B.B) (t : A.Fill) (s : B.Fill),
      A.bd t = ↑a → B.bd s = ↑b → P.canonical a b = (P.I ↑a) s ∧ (P.I ↑a) s = (P.J t) ↑b) ∧
    ∀ (k : A.Filling) (l : B.Filling) (u u' : A.Section) (v v' : B.Section) (H H' : A.H →ₗ[R] B.H →ₗ[R] R),
      (∀ (a : ↥A.B) (b : ↥B.B), ((P.extended k l u v H) ↑a) ↑b = P.canonical a b) ∧
        ∃ C,
          ∀ (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle),
            ((P.extended k l u' v' H') a) b - ((P.extended k l u v H) a) b = (C (A.proj a)) (B.proj b)
'PolymerGas.Dual.linking' depends on axioms: [propext, Classical.choice, Quot.sound]
```
