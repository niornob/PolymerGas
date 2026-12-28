import PolymerGas.Activity.Regrouped
import PolymerGas.Activity.PhysicalTrace
import PolymerGas.Activity.FactorCost

/-! An explicit logarithm of the unnormalized neutral transfer trace. -/

namespace PolymerGas.Activity
open Cubical Cluster
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def traceLog (T : TimeBlocks M m) (β : ℝ) :=
  let X := torus (ZMod N) D L
  factorLog X k M β J K g f +
    regrouped (pairKernel h (by omega) T N L)
      (Sum.elim (traceE (β/M) J f) (traceM h (β/M) K g)) (neutralGas X k M β J K g f)

def pressureCost (N D k m : ℕ) (β B s : ℝ) :=
  factorCost N D k β B s + 2^(D+1)*m + 1

set_option maxHeartbeats 600000 in
theorem finite_log (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s)
    (hL : errorBound D m L ≤ 1 / 2) :
    let T := TimeBlocks.balanced M m hM
    let X := torus (ZMod N) D L
    Complex.exp (traceLog h J K f g T β) = neutralTrace X k M β J K g f ∧
    ‖traceLog h J K f g T β - factorLog X k M β J K g f‖ ≤ 2^(D+1)*(L:ℝ)^D*m + 1 := by
  have ht := equal_steps hr.duration_pos hr.cold hm hM
  have hl (c) := source_pair (g c) (f c) (hg c) (hf c) (hs c)
  have he := (physical_stable h J K f g hr hm hM hJ hK hf hg hs hL).expansion hL
  have hb := hr.duration_pos.le.trans hr.cold
  constructor
  · exact trace_exp _ k M β J K g f hb (fun c => (hl c).1) (fun c => (hl c).2)
      (hr.step_half (ht.le 0)) he.2.2.2.2.1
  · simp only [traceLog,add_sub_cancel_left]
    exact he.2.2.2.2.2

set_option maxHeartbeats 600000 in
theorem trace_log_bound {B : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s)
    (hB : Jmin ≤ B) (hJB : ∀ a, J a ≤ B) (hKB : ∀ a, K a ≤ B)
    (hL : errorBound D m L ≤ 1 / 2) :
    ‖traceLog h J K f g (TimeBlocks.balanced M m hM) β‖ ≤
      pressureCost N D k m β B s * (L:ℝ)^D := by
  have ht := equal_steps hr.duration_pos hr.cold hm hM
  have hl (c) := source_pair (g c) (f c) (hg c) (hf c) (hs c)
  have hh := hr.coupling.le
  have hc := factor_cost J K f g (hr.duration_pos.le.trans hr.cold) (hh.trans hB) hr.source
    (fun i => ⟨hh.trans (hJ i),hJB i⟩) (fun i => ⟨hh.trans (hK i),hKB i⟩)
    (fun c => (hl c).1) (fun c => (hl c).2) (hr.step_half (ht.le 0))
  have hr' := (finite_log h J K f g hr hm hM hJ hK hf hg hs hL).2
  have hv : (1:ℝ) ≤ (L:ℝ)^D := one_le_pow₀ (by exact_mod_cast NeZero.one_le (n := L))
  have hn := (norm_add_le _ _).trans (add_le_add hr' hc)
  rw [sub_add_cancel] at hn
  unfold pressureCost
  linarith

end
end PolymerGas.Activity
