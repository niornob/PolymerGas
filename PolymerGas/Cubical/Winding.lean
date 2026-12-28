import PolymerGas.Cubical.Homology
import PolymerGas.Cubical.FiberBound

/-! A nontrivial p-cycle must use at least one p-cell over each
base point of some p-dimensional coordinate projection. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero N] [NeZero L] {p : ℤ}

theorem projected_coefficient (z : ((torus (ZMod N) d L).presentation p).Cycle)
    (S : Directions d (p+1)) (x : S.val → ZMod L) :
    (∑ c : Cell d L (p+1), if c.val.2 = S.val ∧ restrict S.val c.val.1 = x
      then z.val c else 0) =
      periods (ZMod N) d L p (((torus (ZMod N) d L).presentation p).proj z) S := by
  rw [← period_const _ S x]
  unfold period
  rw [evaluate_proj]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro c _
  simp [probe]

theorem winding_projection (z : ((torus (ZMod N) d L).presentation p).Cycle)
    (hz : ((torus (ZMod N) d L).presentation p).proj z ≠ 0) :
    ∃ S : Directions d (p+1), ∀ x : S.val → ZMod L,
      ∃ c : Cell d L (p+1), z.val c ≠ 0 ∧ c.val.2 = S.val ∧ restrict S.val c.val.1 = x := by
  have hn : periods (ZMod N) d L p (((torus (ZMod N) d L).presentation p).proj z) ≠ 0 :=
    fun h => hz (periods_zero z h)
  obtain ⟨S, hS⟩ := Function.ne_iff.mp hn
  refine ⟨S, fun x => ?_⟩
  by_contra he
  apply hS
  rw [← projected_coefficient z S x]
  apply Finset.sum_eq_zero
  intro c _
  split
  · next h => exact by_contra fun hc => he ⟨c, hc, h⟩
  · rfl

theorem winding_support (z : ((torus (ZMod N) d L).presentation p).Cycle)
    (hz : ((torus (ZMod N) d L).presentation p).proj z ≠ 0) :
    L ^ (p+1).toNat ≤ (Finset.univ.filter (fun c : Cell d L (p+1) => z.val c ≠ 0)).card := by
  obtain ⟨S, hS⟩ := winding_projection z hz
  have he : S.val.card = (p+1).toNat := by simpa using congrArg Int.toNat S.property
  have hb := fiber_bound (A := Cell d L (p+1)) z.val (fun c => restrict S.val c.val.1) (by
    intro x
    obtain ⟨c, hc, _, hr⟩ := hS x
    exact ⟨c, hc, hr⟩)
  rw [Fintype.card_fun, Fintype.card_coe, ZMod.card, he] at hb
  exact hb

end
end PolymerGas.Cubical
