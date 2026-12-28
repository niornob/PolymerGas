import PolymerGas.Point.Star

/-! All one-star histories have nonnegative weight before the commutation phases. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

def starWeight (t J : ℝ) (l : ZMod N) :=
  (if l = 0 then (1:ℝ) else 0) + (Real.exp (t*J) - 1) / N

omit [NeZero N] in
theorem star_complex (t J : ℝ) (l : ZMod N) :
    (starWeight t J l : ℂ) = Vperp t J l := by
  simp [starWeight,Vperp,delta,Complex.ofReal_exp,apply_ite]

omit [NeZero N] in
theorem star_nonneg {t J : ℝ} (ht : 0 ≤ t) (hJ : 0 ≤ J) (l : ZMod N) :
    0 ≤ starWeight t J l := by
  have he := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hJ))
  unfold starWeight
  split <;> positivity

def starNorm (M : ℕ) [NeZero M] (β J : ℝ) (l : ZMod N) :=
  ∑ n : ZMod M → ZMod N, if ∑ i, n i = l then
    ∏ i, ‖Vperp (↑(β/M : ℝ)) J (n i)‖ else 0

theorem star_norm (M : ℕ) [NeZero M] {β J : ℝ} (hb : 0 ≤ β) (hJ : 0 ≤ J) (l : ZMod N) :
    starNorm M β J l = starWeight β J l := by
  apply Complex.ofReal_injective
  rw [star_complex, ← star_mesh M,starNorm,starMass,Complex.ofReal_sum]
  refine Finset.sum_congr (by ext; simp) fun n _ => ?_
  split
  · rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← star_complex,Complex.norm_real,Real.norm_of_nonneg (star_nonneg (by positivity) hJ _)]
  · rfl

def starBase (N : ℕ) (β J : ℝ) := 1 + (Real.exp (β*J)-1) / N

def ratio (N : ℕ) (β J : ℝ) :=
  (Real.exp (β*J)-1) / (Real.exp (β*J) + N - 1)

omit [NeZero N] in
theorem base_pos {β J : ℝ} (hb : 0 ≤ β) (hJ : 0 ≤ J) :
    0 < starBase N β J := by
  have he := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb hJ))
  unfold starBase
  positivity

theorem star_ratio (M : ℕ) [NeZero M] {β J : ℝ} (hb : 0 ≤ β) (hJ : 0 ≤ J) (l : ZMod N) :
    starNorm M β J l / starBase N β J = if l = 0 then 1 else ratio N β J := by
  rw [star_norm M hb hJ l, starWeight]
  split
  · exact div_self (base_pos hb hJ).ne'
  · have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    have hc : 0 < Real.exp (β*J) + N - 1 := by linarith [Real.one_le_exp (mul_nonneg hb hJ)]
    have he := base_pos (N := N) hb hJ
    rw [zero_add,ratio,div_eq_div_iff he.ne' hc.ne',starBase]
    field_simp
    ring

end
end PolymerGas.Point
