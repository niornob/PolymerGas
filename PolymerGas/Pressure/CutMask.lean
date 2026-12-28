import PolymerGas.Pressure.Deletion
import PolymerGas.Pressure.MaskedSum

/-! Removing couplings and the two source arrays preserves the Hermitian mode condition. -/

namespace PolymerGas.Pressure
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} {p : ℕ}

def maskData (u : HermitianData X p)
    (A : Finset (X.cell p)) (B : Finset (X.cell (p+1+1))) (S : Finset (X.cell (p+1))) :
    HermitianData X p where
  J a := if a ∈ A then 0 else u.J a
  K c := if c ∈ B then 0 else u.K c
  g b := if b ∈ S then 0 else u.g b
  f b := if b ∈ S then 0 else u.f b
  realJ a := by split <;> simp [u.realJ]
  realK c := by split <;> simp [u.realK]
  shift b j := by split <;> simp [u.shift]
  clock b j := by split <;> simp [u.clock]

theorem mask_modes {I : Type} [Fintype I] (S : Finset I) [DecidableEq I]
    (f g : I → ZMod N → ℂ) {s : ℝ} (h : ∀ b, ∑ j, (‖g b j‖ + ‖f b j‖) ≤ s) :
    (∑ b, ∑ j, ‖f b j - (if b ∈ S then 0 else f b) j‖) +
    (∑ b, ∑ j, ‖g b j - (if b ∈ S then 0 else g b) j‖) ≤ S.card * s := by
  rw [add_comm,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ b, if b ∈ S then s else 0 := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : b ∈ S
      · simpa [hb,Finset.sum_add_distrib] using h b
      · simp [hb]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem mask_cost (u : HermitianData X p) (A : Finset (X.cell p))
    (B : Finset (X.cell (p+1+1))) (S : Finset (X.cell (p+1)))
    {C s : ℝ} (hj : ∀ a, ‖u.J a‖ ≤ C) (hk : ∀ c, ‖u.K c‖ ≤ C)
    (hs : ∀ b, ∑ j, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) :
    editCost u (maskData u A B S) ≤ (A.card + (B.card:ℝ)) * C + S.card * s := by
  unfold editCost changeCost
  rw [add_add_add_comm,add_mul,add_comm ((A.card:ℝ)*C)]
  exact add_le_add (add_le_add (masked_sum B _ hk) (masked_sum A _ hj))
    (mask_modes S u.f u.g hs)

end
end PolymerGas.Pressure
