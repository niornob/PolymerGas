import PolymerGas.Pressure.CutMask

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Pressure

variable {N : ℕ} [NeZero N] {I : Type}

/-- The constant Fourier term multiplies the identity even at a deleted site. -/
def retainMode (U : Finset I) (g : I → ZMod N → ℂ) (b : I) (j : ZMod N) :=
  if b ∈ U ∧ j ≠ 0 then 0 else g b j

omit [NeZero N] in
theorem retain_zero (U : Finset I) (g : I → ZMod N → ℂ) (b : I) :
    retainMode U g b 0 = g b 0 := by simp [retainMode]

omit [NeZero N] in
theorem retain_symm (U : Finset I) (g : I → ZMod N → ℂ)
    (h : ∀ b j, starRingEnd ℂ (g b j) = g b (-j)) (b : I) (j : ZMod N) :
    starRingEnd ℂ (retainMode U g b j) = retainMode U g b (-j) := by
  by_cases hb : b ∈ U <;> by_cases hj : j = 0 <;> simp [retainMode,h,hb,hj]

theorem mode_edit (U : Finset I) (g : I → ZMod N → ℂ) (b : I) :
    ∑ j, ‖g b j - retainMode U g b j‖ =
      if b ∈ U then ∑ j ∈ Finset.univ.erase 0, ‖g b j‖ else 0 := by
  by_cases h : b ∈ U
  · rw [if_pos h,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod N))]
    simp only [retain_zero,sub_self,norm_zero,add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      rw [retainMode,if_pos ⟨h,(Finset.mem_erase.mp hj).1⟩,sub_zero]
  · simp [retainMode,h]

theorem source_edit [Fintype I] (U : Finset I) (f g : I → ZMod N → ℂ) {s : ℝ}
    (h : ∀ b, ∑ j ∈ Finset.univ.erase 0, (‖g b j‖ + ‖f b j‖) ≤ s) :
    (∑ b, ∑ j, ‖f b j - retainMode U f b j‖) +
      (∑ b, ∑ j, ‖g b j - retainMode U g b j‖) ≤ U.card * s := by
  rw [add_comm,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ b, if b ∈ U then s else 0 := by
      apply Finset.sum_le_sum
      intro b _
      rw [mode_edit,mode_edit]
      by_cases hb : b ∈ U
      · simpa [hb,Finset.sum_add_distrib] using h b
      · simp [hb]
    _ = _ := by rw [← Finset.sum_filter]; simp

end
end PolymerGas.Thermal
