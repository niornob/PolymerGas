import PolymerGas.Percolation.Tilt
import PolymerGas.Percolation.FairInfluence
import Mathlib.Algebra.Ring.GeomSum

/-! Flatten the independent blocks to a fair Boolean cube. The sum of the
crossing bounds of one block stays below two at every precision. -/
namespace PolymerGas.Percolation
open Filter Topology
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

def signedCode (g : (I → Fin r → Bool) → ℝ) (v : I × Fin r → Bool) :=
  2 * g (Function.curry v) - 1

theorem average_curry (g : (I → Fin r → Bool) → ℝ) :
    average (fun v : I × Fin r → Bool => g (Function.curry v)) = blockMean g := by
  let e := Equiv.curry I (Fin r) Bool
  rw [average, blockMean, Fintype.card_congr e, ← Equiv.sum_comp e g]
  rfl

omit [Fintype I] in
theorem curry_flip (j : I) (k : Fin r) (v : I × Fin r → Bool) :
    Function.curry (bitFlip (j,k) v) = changeBlock j k (Function.curry v) := by
  funext i t
  by_cases hi : i = j
  · subst i
    simp [changeBlock, bitFlip, Function.curry]
  · simp [changeBlock, bitFlip, Function.curry, hi]

theorem signedCode_influence (g : (I → Fin r → Bool) → ℝ) (hg : ∀ u, g u = 0 ∨ g u = 1)
    (j : I) (k : Fin r) :
    influence (signedCode g) (j,k) =
      blockMean (fun u => |g u - g (changeBlock j k u)|) := by
  rw [influence, ← average_curry]
  congr 1
  funext v
  rw [bitDiff, signedCode, signedCode, curry_flip]
  rcases hg (Function.curry v) with h | h <;>
    rcases hg (changeBlock j k (Function.curry v)) with h' | h' <;> norm_num [h,h']

theorem signedCode_variance (g : (I → Fin r → Bool) → ℝ) (hg : ∀ u, g u = 0 ∨ g u = 1) :
    average (fun v => signedCode g v ^ 2) - (average (signedCode g))^2 =
      4 * blockMean g * (1 - blockMean g) := by
  have he (v : I × Fin r → Bool) : signedCode g v ^ 2 = 1 := by
    rcases hg (Function.curry v) with h | h <;> norm_num [signedCode,h]
  have hm : average (signedCode g) = 2 * blockMean g - 1 := by
    rw [← average_curry]
    have hp : (Fintype.card (I × Fin r → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold average signedCode
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hp, mul_left_comm]
  have ha : average (fun _ : I × Fin r → Bool => (1:ℝ)) = 1 :=
    (average_curry (fun _ : I → Fin r → Bool => 1)).trans (blockMean_const _)
  simp only [he, hm, ha]
  ring

theorem block_sum_bound (r : ℕ) :
    (∑ k : Fin r, ((2 * 2^k.val : ℕ) : ℝ) / (2:ℝ)^r) ≤ 2 := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (2:ℝ)^r)]
  have h := geom_sum_mul (2:ℝ) r
  linarith

theorem block_one_bound (k : Fin r) : ((2 * 2^k.val : ℕ) : ℝ) / (2:ℝ)^r ≤ 1 := by
  rw [div_le_one (by positivity : 0 < (2:ℝ)^r), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) k.isLt

theorem block_variance (g : (I → Fin r → Bool) → ℝ) (hg : ∀ u, g u = 0 ∨ g u = 1)
    (D : I → ℝ) (hD : 0 ≤ D) (M : ℝ) (hM : ∀ i, D i ≤ M)
    (h : ∀ i (k : Fin r), blockMean (fun u => |g u - g (changeBlock i k u)|) ≤
      ((2 * 2^k.val : ℕ) : ℝ) / (2:ℝ)^r * D i) (n : ℕ) :
    4 * blockMean g * (1 - blockMean g) ≤
      2 * (∑ i, D i) / ((n:ℝ)+1) + 3^n * (2 * ∑ i, D i) * Real.sqrt M := by
  have hs (v) : signedCode g v = -1 ∨ signedCode g v = 1 := by
    rcases hg (Function.curry v) with h' | h' <;> norm_num [signedCode,h']
  have hi (i : I) (k : Fin r) := (signedCode_influence g hg i k).trans_le (h i k)
  have hb (t : I × Fin r) : influence (signedCode g) t ≤ M :=
    (hi t.1 t.2).trans ((mul_le_of_le_one_left (hD _) (block_one_bound _)).trans (hM _))
  have ht : (∑ t, influence (signedCode g) t) ≤ 2 * ∑ i, D i := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.sum_le_sum (fun k _ => hi i k)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (block_sum_bound r) (hD _)
  rw [← signedCode_variance g hg]
  apply (fair_influence_bound _ hs n M hb).trans
  exact add_le_add (div_le_div_of_nonneg_right ht (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (Real.sqrt_nonneg _))

end
end PolymerGas.Percolation
