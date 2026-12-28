import PolymerGas.Thermal.ShortScale
import PolymerGas.Thermal.GibbsTail

/-! Theorem 4.4(i), component tail for the short circles. Both constants
and the lower cutoff in L are independent of the temperature. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Pressure Quantum Filter

variable {N D k q : ℕ} [NeZero N]
    {ε Jmin s : ℝ}

theorem short_tail (h : (k : ℤ)+1+1+(q+1)+1 = D) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ),
      Extended N D (k+2) ε Jmin β s →
      (∀ a, Jmin ≤ (u.J a).re) → (∀ a, Jmin ≤ (u.K a).re) →
      (∀ c, ∑ j, ‖u.f c j‖ ≤ s) → (∀ c, ∑ j, ‖u.g c j‖ ≤ s) →
      ⌊β/duration ε Jmin⌋₊ ≤ 8 * L → ∀ r : ℕ, 0 < r →
      probability (torus (ZMod N) D L) (k+1) (componentEvent h r)
        (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ≤
        decayFactor D (N*ε) * (L:ℝ)^(D+1) * Real.exp (-decayRate D (N*ε) * r) := by
  filter_upwards [short_cutoff D] with L hl
  intro _ u β hr hJ hK hf hg hm r hr'
  let m := ⌊β/duration ε Jmin⌋₊
  haveI : NeZero m := ⟨(Nat.floor_pos.mpr ((one_le_div hr.duration_pos).mpr hr.cold)).ne'⟩
  exact (gibbs_tail h u β hr hJ hK hf hg (show m = _ from rfl) r ((r-1)/(2*D))
    (index_lt hr' (by omega)) (index_lt hr' (by omega)) (hl m hm)).trans
    (short_decay (by omega) hr.small.1 hr.small.2 hm r)

end
end PolymerGas.Thermal
