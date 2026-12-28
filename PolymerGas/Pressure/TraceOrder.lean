import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Interpolating inside the positive cone compares traces of powers.
No simultaneous diagonalization of the endpoints is required. -/

namespace PolymerGas.Pressure
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D : Matrix ι ι ℂ}

theorem factor_psd (hd : D.PosSemidef) : ∃ U, D = Uᴴ * U :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg

theorem trace_pair_nonneg (ha : A.PosSemidef) (hd : D.PosSemidef) :
    0 ≤ (A * D).trace := by
  obtain ⟨U,rfl⟩ := factor_psd hd
  rw [← mul_assoc,trace_mul_cycle]
  exact (ha.mul_mul_conjTranspose_same U).trace_nonneg

theorem trace_slope_nonneg (ha : A.PosSemidef) (hd : D.PosSemidef) (n : ℕ) :
    0 ≤ (∑ i ∈ Finset.range n, A ^ (n.pred - i) * D * A ^ i).trace.re := by
  rw [trace_sum,Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [trace_mul_cycle,← pow_add]
  exact (Complex.nonneg_iff.mp (trace_pair_nonneg (ha.pow _) hd)).1

theorem trace_power_le (ha : A.PosSemidef) (hab : (B-A).PosSemidef) (n : ℕ) :
    (A^n).trace.re ≤ (B^n).trace.re := by
  let T : Matrix ι ι ℂ →L[ℝ] ℂ := ⟨traceLinearMap _ ℝ ℂ,continuous_id.matrix_trace⟩
  let R := Complex.reCLM.comp T
  let f := fun t : ℝ => A + t • (B-A)
  let g := fun t => R (f t ^ n)
  have hg (t : ℝ) : HasDerivAt g
      (R (∑ i ∈ Finset.range n, f t ^ (n.pred - i) * (B-A) * f t ^ i)) t := by
    have hh : HasDerivAt f (B-A) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (B-A)).const_add A)
    exact R.hasFDerivAt.comp_hasDerivAt t (hh.fun_pow' n)
  have hm : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hg t).deriv]
    exact trace_slope_nonneg (ha.add (hab.smul (show 0 ≤ t from interior_subset ht))) hab n
  have h := hm (Set.self_mem_Ici (a := (0:ℝ))) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simpa only [g,f,zero_smul,add_zero,one_smul,add_sub_cancel] using h

end
end PolymerGas.Pressure
