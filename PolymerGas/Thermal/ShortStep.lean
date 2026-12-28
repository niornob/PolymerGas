import PolymerGas.Thermal.PlainTrace
import PolymerGas.Thermal.UniformBlocks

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
variable (r : ℕ) (hr' : 0 < r)
    (hl : ∀ m ≤ 8 * L, 2 * largeCost D m L ≤ Real.log (3/2))

def shortBound (D L : ℕ) (b : ℝ) (r : ℕ) :=
  decayFactor D b * (L:ℝ)^(D+1) * Real.exp (-decayRate D b * r)

include hr hJ hK hf hg hr' hl

theorem compressed_tail {a : ℕ} (ha : 0 < a)
    (hw : duration ε Jmin/2 ≤ a*t ∧ a*t ≤ 2*duration ε Jmin) :
    probability (X) (k+1) (componentEvent h r) (stepState u t (8*L*a)) ≤
      shortBound D L (N*ε) r := by
  have hp := NeZero.pos L
  have h₀ := extended_resize hr (show 2 ≤ 8*L by omega) hw.1
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 8*L*a ≠ 0 by positivity)
  rw [hn] at h₀ ⊢
  obtain ⟨hz,hx⟩ := uniform_refined hr.duration_pos ha hn.symm hw
  rw [← step_state]
  have ht : (↑(n+1:ℕ) * t : ℝ) / ↑(n+1:ℕ) = t := repeated_step t
  refine (timed_tail h u _ n h₀ hJ hK hf hg r ((r-1)/(2*D))
    (index_lt hr' (by omega)) (index_lt hr' (by omega)) (hl (8*L) le_rfl)
    (by rw [ht]; exact hz) (by rw [ht]; exact hx)).trans ?_
  exact short_decay (by omega) hr.small.1 hr.small.2 le_rfl r

theorem direct_tail {m M : ℕ} [NeZero m] (hm : m = ⌊β/duration ε Jmin⌋₊)
    (hM : m ≤ M) (hs : m ≤ 8 * L) :
    probability (X) (k+1) (componentEvent h r)
      (symState (X) (k+1) u.J u.K u.g u.f β M) ≤ shortBound D L (N*ε) r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 from
    (lt_of_lt_of_le (NeZero.pos m) hM).ne')
  obtain ⟨ht,hu⟩ := refined_durations hr.duration_pos hr.cold hm hM
  exact (timed_tail h u β n hr hJ hK hf hg r ((r-1)/(2*D))
    (index_lt hr' (by omega)) (index_lt hr' (by omega)) (hl m hs) ht hu).trans
      (short_decay (by omega) hr.small.1 hr.small.2 hs r)

end
end PolymerGas.Thermal
