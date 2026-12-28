import PolymerGas.Pressure.MixedContinuity
import PolymerGas.Pressure.ExtendedActivity
import PolymerGas.Pressure.FiniteTrace
import PolymerGas.Pressure.Correction
import PolymerGas.Activity.FinitePressure

/-! The two-species pressure inherits holomorphy from the finite transfer trace. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
variable (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
variable {ε A β r : ℝ}

theorem extended_holomorphic (hr : Extended N D (k+2) ε A β r)
    (hm : m = ⌊β / duration ε A⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, A ≤ J a) (hK : ∀ a, A ≤ K a)
    (hl : errorBound D m L ≤ 1 / 2) :
    DifferentiableOn ℂ (fun t : Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1)) =>
      reduced h J K (clockSource t) (shiftSource t) (TimeBlocks.balanced M m hM) β)
      (Metric.ball 0 r) := by
  let V := Metric.ball (0 : Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1))) r
  let T := TimeBlocks.balanced M m hM
  have ht := equal_steps hr.duration_pos hr.cold hm hM
  have hq := hr.step_half (ht.le 0)
  have hb := hr.duration_pos.le.trans hr.cold
  have hs (t) (ht : t ∈ V) := (norm_le_iff t hr.source).mp
    (le_of_lt (by simpa [V] using ht : ‖t‖ < r))
  have hmodes (t) (ht : t ∈ V) (b : (torus (ZMod N) D L).cell ((k:ℤ)+1+1)) := source_pair _ _
    (read_zero Sum.inl t b) (read_zero Sum.inr t b) (hs t ht b)
  have ha : ContinuousOn (fun t => factorLog (torus (ZMod N) D L) k M β J K (shiftSource t) (clockSource t)) V :=
    continuousOn_const.add ((field_continuous (U := V) Sum.inl M hb hq
      (fun t hv b => (hmodes t hv b).1)).add
        (field_continuous (U := V) Sum.inr M hb hq (fun t hv b => (hmodes t hv b).2)))
  have hc (t) (hv : t ∈ V) := physical_stable h J K _ _ hr hm hM hJ hK
    (read_zero Sum.inr t) (read_zero Sum.inl t) (hs t hv) hl
  have hh := mixed_continuous (U := V) (T := T) h
    (fun t => traceE (β/M) J (clockSource t)) (fun t => traceM h (β/M) K (shiftSource t))
    (electric_continuous (U := V) J (ht.nonneg 0) hq (fun t hv b => (hmodes t hv b).2))
    (magnetic_continuous (U := V) h K (ht.nonneg 0) hq (fun t hv b => (hmodes t hv b).1))
    (fun t hv => (hc t hv).1.1)
  have he (t) (hv : t ∈ V) := (finite_log h J K _ _ hr hm hM hJ hK
    (read_zero Sum.inr t) (read_zero Sum.inl t) (hs t hv) hl).1
  have hf := finite_trace_entire (torus (ZMod N) D L) (k+1) (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) M
  have hp := corrected_continuous (R := fun t => Activity.remainder (pairKernel h (by omega) T N L)
    (Sum.elim (traceE (β/M) J (clockSource t)) (traceM h (β/M) K (shiftSource t)))
    (neutralGas (torus (ZMod N) D L) k M β J K (shiftSource t) (clockSource t))) hf.continuous.continuousOn ha hh
    (fun t hv => ((hc t hv).expansion hl).1.trans hl) he
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  refine log_lift_on (pow_ne_zero D hn) Metric.isOpen_ball hf (hp.div_const _) ?_
  intro t hv
  rw [reduced_mul]
  exact he t hv

end
end PolymerGas.Pressure
