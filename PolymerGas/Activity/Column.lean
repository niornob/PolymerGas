import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.ZMod.Basic

namespace PolymerGas.Activity

open Finset

theorem column_convexity {N : ℕ} [NeZero N] {I : Type} [Fintype I]
    (t : I → ℝ) (u : I → ZMod N) (β J : ℝ) (hb : 0 < β)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = β) :
    (∑ x : ZMod N, Real.exp (-J * ∑ i, if x + u i = 0 then 0 else t i)) ≤
      1 + ((N : ℝ) - 1) * Real.exp (-β * J) := by
  classical
  let p : ZMod N → I → ℝ := fun x i => if x + u i = 0 then 0 else -β * J
  have hw : ∑ i, t i / β = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hs, mul_inv_cancel₀ hb.ne']
  have hone (i : I) : ∑ x, Real.exp (p x i) = 1 + ((N : ℝ) - 1) * Real.exp (-β * J) := by
    have he (x : ZMod N) : Real.exp (p x i) =
        (if x = -u i then 1 - Real.exp (-β * J) else 0) + Real.exp (-β * J) := by
      by_cases h : x = -u i <;> simp [p, add_eq_zero_iff_eq_neg, h]
    simp only [he, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  calc
    _ ≤ ∑ x, ∑ i, (t i / β) * Real.exp (p x i) := by
      apply Finset.sum_le_sum
      intro x _
      have h := ConvexOn.map_sum_le convexOn_exp
        (t := Finset.univ) (w := fun i => t i / β) (p := p x)
        (fun i _ => div_nonneg (ht i) hb.le) hw (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at h
      refine le_trans (le_of_eq ?_) h
      apply congrArg Real.exp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : x + u i = 0
      · simp [p, he]
      · simp only [p, if_neg he]
        field_simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hone, ← Finset.sum_mul, hw, one_mul]

end PolymerGas.Activity
