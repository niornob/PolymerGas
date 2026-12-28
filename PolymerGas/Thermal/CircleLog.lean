import PolymerGas.Thermal.CircleGas
import PolymerGas.Thermal.CoverScale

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

variable (b a : ℕ) [NeZero b] [NeZero a]

def equalBlocks := TimeBlocks.balanced (b*a) b (Nat.le_mul_of_pos_right _ (NeZero.pos a))

def equalKernel (N L : ℕ) [NeZero N] [NeZero L] :=
  pairKernel h (by omega) (equalBlocks b a) N L

def equalWeights := circleWeights h u t (equalBlocks b a)

def plainCoeff {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m) :=
  lightCoeff (pairKernel h (by omega) T N L) (circleWeights h u t T)
    (Sum.elim siteSize siteSize) (L/8)

def circleCoeff := plainCoeff h u t (equalBlocks b a)

def circleLog := ∑' n, circleCoeff h u t b a n

theorem circle_light {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m)
    (hm : m ≤ 16*L) (hc : coverCost D L ≤ 1/8)
    (hz : Stable (pairKernel h (by omega) T N L) (circleWeights h u t T)
      (Sum.elim siteSize siteSize) D L m (circleGas h u t T)) :
    ∃ e : ℂ, Complex.exp ((∑' n, plainCoeff h u t T n) + e) = circleGas h u t T ∧
      ‖e‖ ≤ coverError D L := by
  obtain ⟨e,he,hn⟩ := log_light _ _ _ (L/8) (correction_le hm hc).2 _ hz
  exact ⟨e,he,hn.trans (cover_budget hm hc)⟩

variable {β ε Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ (u.J a).re) (hK : ∀ a, Jmin ≤ (u.K a).re)
    (hf : ∀ c, ∑ j, ‖u.f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖u.g c j‖ ≤ s)

include hr hJ hK hf hg in
theorem circle_expansion_aux {M m : ℕ} [NeZero M] [NeZero m]
    (hd : Durations m (fun _ : ZMod M => t) β (duration ε Jmin))
    (hm : m ≤ 16*L) (hc : coverCost D L ≤ 1/8) :
    let T := TimeBlocks.balanced M m hd.blocks
    ∃ e : ℂ, Matrix.trace (stepMatrix u t ^ M) =
      degeneracy N D k * localFactor u t ^ M * Complex.exp ((∑' n, plainCoeff h u t T n) + e) ∧
      ‖e‖ ≤ coverError D L := by
  intro T
  have hz := circle_stable h u t hr hJ hK hf hg hd (correction_le hm hc).2
  obtain ⟨e,he,hn⟩ := circle_light h u t T hm hc hz
  exact ⟨e,by rw [circle_trace h u t T,he],hn⟩

include hr hJ hK hf hg in
theorem circle_expansion (hb : 2 ≤ b) (hm : b ≤ 16*L)
    (hw : duration ε Jmin/2 ≤ a*t ∧ a*t ≤ 2*duration ε Jmin)
    (hc : coverCost D L ≤ 1/8) :
    ∃ e : ℂ, Matrix.trace (stepMatrix u t ^ (b*a)) =
      degeneracy N D k * localFactor u t ^ (b*a) * Complex.exp (circleLog h u t b a + e) ∧
      ‖e‖ ≤ coverError D L := by
  have hr' := extended_resize hr hb hw.1
  have hd := uniform_plain (b := b) hr.duration_pos (NeZero.pos a) hw
  exact circle_expansion_aux h u t hr' hJ hK hf hg hd hm hc

end
end PolymerGas.Thermal
