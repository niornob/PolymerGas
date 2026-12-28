import PolymerGas.Pressure.UniformLog
import PolymerGas.Pressure.ExtendedLimit
import PolymerGas.Activity.ClusterBounds

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Cubical Activity Gas Quantum
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β A s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)

def extendedSeries (T : TimeBlocks M m) (β : ℝ) :
    LogSeries (Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1))) where
  reference x := factorLog (torus (ZMod N) D L) k M β J K (shiftSource x) (clockSource x)
  connected x := logCoeff (pairKernel h (by omega) T N L)
    (Sum.elim (traceE (β/M) J (clockSource x)) (traceM h (β/M) K (shiftSource x)))
  mass x := tupleMass (pairKernel h (by omega) T N L)
    (Sum.elim (traceE (β/M) J (clockSource x)) (traceM h (β/M) K (shiftSource x)))
  dominates _ := tuple_dominates _ _
  correction x := Activity.remainder (pairKernel h (by omega) T N L)
    (Sum.elim (traceE (β/M) J (clockSource x)) (traceM h (β/M) K (shiftSource x)))
    (neutralGas (torus (ZMod N) D L) k M β J K (shiftSource x) (clockSource x))

theorem extended_series (hr : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) (hM : m ≤ M)
    (hj : ∀ a, A ≤ J a) (hk : ∀ c, A ≤ K c) (hl : errorBound D m L ≤ 1 / 2) :
    let T := TimeBlocks.balanced M m hM
    AbsoluteLog (extendedSeries h J K T β) (closedBall 0 s) ((L:ℂ)^D)
      (fun x => reduced h J K (clockSource x) (shiftSource x) T β) 1
      (2^(D+1)*(m:ℝ)*(L:ℝ)^D) := by
  let T := TimeBlocks.balanced M m hM
  let a : Electric T N D L k ⊕ Magnetic T N D L q → ℝ := Sum.elim siteSize siteSize
  have ha (i) : 1 ≤ a i := by
    rcases i with x | x <;> simp only [a,Sum.elim_inl,Sum.elim_inr,siteSize] <;>
      exact_mod_cast (Finset.card_pos.mpr (supp_nonempty x) : 1 ≤ (supp x).card)
  have hc (x : Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1))) (hx : x ∈ closedBall 0 s) :=
    physical_stable h J K _ _ hr hm hM hj hk (read_zero Sum.inr x) (read_zero Sum.inl x)
      ((norm_le_iff x hr.source).mp (by simpa using hx)) hl
  rw [mul_right_comm _ (m:ℝ)]
  refine absolute_log zero_lt_one ?_ ?_ ?_
  · intro x hx n
    exact mass_bound (pairKernel h (by omega) T N L) _ a ha
      (by positivity) (fun k => by simpa only [mul_one] using (hc x hx).1.2.2.2.2.2 k) n
  · intro x hx
    exact ((hc x hx).expansion hl).1.trans hl
  · intro x _
    exact reduced_mul h J K (clockSource x) (shiftSource x) T β

end
end PolymerGas.Pressure
