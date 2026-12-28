import PolymerGas.Point.StarMass

/-! A fixed star power has geometric suppression uniformly in the mesh. Phases can only reduce the bound. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

theorem ratio_range {β J : ℝ} (hb : 0 ≤ β) (hJ : 0 ≤ J) :
    0 ≤ ratio N β J ∧ ratio N β J < 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := Real.one_le_exp (mul_nonneg hb hJ)
  have hc : 0 < Real.exp (β*J) + N - 1 := by linarith
  rw [ratio,div_lt_iff₀ hc]
  exact ⟨div_nonneg (by linarith) hc.le,by linarith⟩

theorem ratio_mono {β J B : ℝ} (hb : 0 ≤ β) (hJ : 0 ≤ J) (hB : J ≤ B) :
    ratio N β J ≤ ratio N β B := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := Real.one_le_exp (mul_nonneg hb hJ)
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hb)
  rw [ratio,ratio,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h hn.le]

variable (M : ℕ) [NeZero M] {β J B : ℝ} (l : ZMod N)

theorem weighted_star (hb : 0 ≤ β) (hJ : 0 ≤ J) (hB : J ≤ B)
    (w : (ZMod M → ZMod N) → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖∑ n : ZMod M → ZMod N, if ∑ i, n i = l then
      w n * ∏ i, Vperp (↑(β/M : ℝ)) J (n i) else 0‖ / starBase N β J ≤
      if l = 0 then 1 else ratio N β B := by
  calc
    _ ≤ starNorm M β J l / starBase N β J := by
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (base_pos hb hJ).le
      refine Finset.sum_le_sum fun n _ => ?_
      split
      · rw [norm_mul,norm_prod]
        exact mul_le_of_le_one_left (by positivity) (hw n)
      · rw [norm_zero]
    _ ≤ _ := by
      rw [star_ratio M hb hJ l]
      split
      · exact le_rfl
      · exact ratio_mono hb hJ hB

end
end PolymerGas.Point
