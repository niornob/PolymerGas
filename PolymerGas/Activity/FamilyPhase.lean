import PolymerGas.Activity.MarkedChange
import PolymerGas.Activity.Canonical
import PolymerGas.Gas.Phases

/-! Recover the canonical mixed factors against bounding totals. Only
the totals are required to lie in the two boundary groups. -/

namespace PolymerGas.Activity
open Cubical Spacetime ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (S : Finset (Spacetime.Col (torus (ZMod N) D L) (p+1) M))
    (V : Finset (Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M))

theorem family_electric (x : Electric T N D L p)
    (a : ((productDual (torus (ZMod N) D L) M).presentation p).B)
    (ha : a.val.val = ∑ y ∈ V, unpair h y) :
    familyMultiplier h hp hq (S.disjSum V) (.inl x) =
      (∏ u ∈ S, exclude u x) *
      stdAddChar (-((productDual (torus (ZMod N) D L) M).intersections p).canonical
        a (primalBd hp x)) := by
  obtain ⟨t,ht⟩ := a.property
  rw [((productDual (torus (ZMod N) D L) M).intersections p).boundary_linking
    a (primalBd hp x) t (filling hp x) ht rfl |>.1]
  rw [familyMultiplier,Finset.prod_disjSum]
  change _ * (∏ y ∈ V, testPhaseE h hp y x) =
    _ * stdAddChar (-(a.val.val ⬝ᵥ filling hp x))
  rw [ha,sum_dotProduct,← Finset.sum_neg_distrib,Gas.char_sum]
  rfl

theorem family_magnetic (y : Magnetic T N D L q)
    (b : ((product (torus (ZMod N) D L) M).presentation p).B)
    (hb : b.val.val = ∑ x ∈ S, x) :
    familyMultiplier h hp hq (S.disjSum V) (.inr y) =
      stdAddChar (-((productDual (torus (ZMod N) D L) M).intersections p).canonical
        (dualBd h hq y) b) * (∏ u ∈ V, exclude u y) := by
  rw [((productDual (torus (ZMod N) D L) M).intersections p).canonical_left
    (dualBd h hq y) b (unpair (p := p+1) (swap_degree h) (filling hq y)) rfl]
  rw [familyMultiplier,Finset.prod_disjSum]
  change (∏ x ∈ S, testPhaseM h hq x y) * _ =
    stdAddChar (-(unpair (p := p+1) (swap_degree h) (filling hq y) ⬝ᵥ b.val.val)) * _
  rw [hb,dotProduct_sum,← Finset.sum_neg_distrib,Gas.char_sum]
  rfl

end
end PolymerGas.Activity
