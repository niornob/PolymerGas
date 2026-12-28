import PolymerGas.Thermal.DoubleLog
import PolymerGas.Thermal.TracePurity
import PolymerGas.Thermal.Domination

/-! Quantitative purity from the finite two-lift property. No choice
of a logarithm of the transfer trace enters the comparison. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure Spacetime Cluster

variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable {β ε Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ (u.J a).re) (hK : ∀ a, Jmin ≤ (u.K a).re)
    (hf : ∀ c, ∑ j, ‖u.f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖u.g c j‖ ≤ s)
variable (hc : coverCost D L ≤ 1/8) (hd : coverError D L ≤ 1/6)

include hr hJ hK hf hg hc hd

theorem double_purity (a : ℕ) [NeZero a]
    (hw : duration ε Jmin/2 ≤ a*t ∧ a*t ≤ 2*duration ε Jmin)
    (hl : CircleLifts h u t a) :
    1 ≤ 2 * degeneracy N D k * purityRatio (stepMatrix u t) (8*L*a) ∧
    |degeneracy N D k * purityRatio (stepMatrix u t) (8*L*a) - 1| ≤ 6 * coverError D L := by
  have hp := NeZero.pos L
  have ht : 0 ≤ t := by
    have := hr.duration_pos
    by_contra! ht
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) ht.le,hw.1]
  obtain ⟨e,he,he'⟩ := circle_expansion h u t (8*L) a hr hJ hK hf hg
    (by omega) (by omega) hw hc
  obtain ⟨f,hf₀,hf'⟩ := circle_expansion h u t (16*L) a hr hJ hK hf hg
    (by omega) le_rfl hw hc
  rw [double_log h u t a hl,
    show 16*L*a = 8*L*a+8*L*a by ring] at hf₀
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  have heq := purity_expansion (step_psd P u t) (8*L*a)
    (powerTrace_pos P u t ht _) (degeneracy N D k) (localFactor u t)
    (circleLog h u t (8*L) a) e f he hf₀
  rw [mul_assoc]
  exact purity_lower heq he' hf' hd

end
end PolymerGas.Thermal
