import Mathlib.Analysis.SpecialFunctions.Exponential

namespace PolymerGas.Activity

open scoped BigOperators

theorem horizontal_histories {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ZMod N → ℂ) (t : I → ℝ) (s : ℝ)
    (hw : ∀ i, w i 0 = 1)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖w i j‖ ≤ Real.exp (t i * s) - 1) :
    (∑ f ∈ Finset.univ.erase (0 : I → ZMod N), ∏ i, ‖w i (f i)‖) ≤
      Real.exp ((∑ i, t i) * s) - 1 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [Pi.zero_apply, hw, norm_one, Finset.prod_const_one]
  rw [← Fintype.prod_sum (fun (i : I) (j : ZMod N) => ‖w i j‖), Finset.sum_mul, Real.exp_sum]
  refine sub_le_sub (Finset.prod_le_prod (fun i _ => by positivity) ?_) le_rfl
  intro i _
  have hi := h i
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hw, norm_one] at hi
  exact (sub_le_sub_iff_right 1).mp hi

end PolymerGas.Activity
