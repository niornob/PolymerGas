import PolymerGas.Pressure.CutVolume
import PolymerGas.Pressure.CutMask
import PolymerGas.Pressure.CutLocal

/-! The two boundary layers of each full box are removed for interactions.
Only sources in the remaining strip are removed. -/

namespace PolymerGas.Pressure
open Cubical Quantum
open scoped Classical
noncomputable section

variable {N d L l p : ℕ} [NeZero N] [NeZero L]
variable (u : HermitianData (torus (ZMod N) d L) p)

def cutData (l : ℕ) :=
  maskData u (cutCells d L l 1 p) (cutCells d L l 1 (p+2)) (cutCells d L l 0 (p+1))

def siteCost (d p : ℕ) (C s : ℝ) :=
  ((d.choose p : ℝ) + d.choose (p+2)) * C + d.choose (p+1) * s

theorem cut_cost (hl : 2 ≤ l) {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hj : ∀ a, ‖u.J a‖ ≤ C) (hk : ∀ c, ‖u.K c‖ ≤ C)
    (hu : ∀ b, ∑ j, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) :
    editCost u (cutData u l) ≤ boundaryRate d L l * (L:ℝ)^d * siteCost d p C s := by
  refine (mask_cost u (cutCells d L l 1 p) (cutCells d L l 1 (p+2))
    (cutCells d L l 0 (p+1)) hj hk hu).trans ?_
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right
      (add_le_add (cut_relative hl (a := 1) le_rfl d L p) (cut_relative hl (a := 1) le_rfl d L (p+2))) hC)
    (mul_le_mul_of_nonneg_right (cut_relative hl zero_le_one d L (p+1)) hs)) ?_
  unfold siteCost
  exact le_of_eq (by ring)

end
end PolymerGas.Pressure
