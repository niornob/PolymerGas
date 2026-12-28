import PolymerGas.Thermal.DoublePurity

/-! Propagate the measurement estimate to any number of blocks and
then to the Gibbs limit, conditional on the finite tuple lift. -/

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

def LiftsInRange (τ : ℝ) :=
  ∀ (a : ℕ) [NeZero a] (t : ℝ), τ/2 ≤ a*t ∧ a*t ≤ 2*τ → CircleLifts h u t a

def longBound (N D k L : ℕ) (b : ℝ) (r : ℕ) :=
  2 * degeneracy N D k * shortBound D L b r

theorem degeneracy_ge (N D k : ℕ) [NeZero N] : 1 ≤ degeneracy N D k :=
  one_le_pow₀ (by exact_mod_cast NeZero.one_le (n := N))

variable (hc : coverCost D L ≤ 1/8) (hd : coverError D L ≤ 1/6)
    (hl : ∀ m ≤ 8 * L, 2 * largeCost D m L ≤ Real.log (3/2))
    (hlift : LiftsInRange h u (duration ε Jmin)) (r : ℕ) (hr' : 0 < r)

include hr hJ hK hf hg hc hd hl hlift hr'

theorem mesh_tail (M : ℕ) (hM : ⌊β/duration ε Jmin⌋₊ ≤ M) :
    probability (X) (k+1) (componentEvent h r)
      (symState (X) (k+1) u.J u.K u.g u.f β M) ≤ longBound N D k L (N*ε) r := by
  let m := ⌊β/duration ε Jmin⌋₊
  have hm : 0 < m := blocks_pos hr.duration_pos hr.cold
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero M := ⟨(hm.trans_le hM).ne'⟩
  have hp : 1 ≤ 2 * degeneracy N D k := by linarith [degeneracy_ge N D k]
  by_cases hs : m ≤ 8*L
  · refine (direct_tail h u hr hJ hK hf hg r hr' hl (show m = _ from rfl) hM hs).trans
      (le_mul_of_one_le_left ?_ hp)
    have := (decay_positive (by omega) hr.small.1 hr.small.2).1
    unfold shortBound
    positivity
  obtain ⟨ha,hle,hw⟩ := comparison_mesh hr.duration_pos hr.cold (show m = _ from rfl)
    hM (lt_of_not_ge hs)
  haveI : NeZero (M/m) := ⟨ha.ne'⟩
  have ht : 0 ≤ β / M := div_nonneg (hr.duration_pos.trans_le hr.cold).le (by positivity)
  have hpur := (double_purity h u (β/M) hr hJ hK hf hg hc hd (M/m) hw
    (hlift _ _ hw)).1
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  have hn : 0 ≤ 2 * degeneracy N D k := zero_le_one.trans hp
  exact (long_comparison P u _ (componentEvent h r) ht hle hn hpur).trans
    (mul_le_mul_of_nonneg_left (compressed_tail h u _ hr hJ hK hf hg r hr' hl ha hw) hn)

theorem quantum_tail :
    probability (X) (k+1) (componentEvent h r) (gibbsState (X) (k+1) u.J u.K u.g u.f β) ≤
      longBound N D k L (N*ε) r := by
  have hp := probability_limit (Point.gridPair N D L (k+1) (q+1) (by omega))
    u (hr.duration_pos.trans_le hr.cold).le (componentEvent h r)
  exact le_of_tendsto hp ((Filter.eventually_ge_atTop ⌊β/duration ε Jmin⌋₊).mono
    (fun M hM => mesh_tail h u hr hJ hK hf hg hc hd hl hlift r hr' M hM))

end
end PolymerGas.Thermal
