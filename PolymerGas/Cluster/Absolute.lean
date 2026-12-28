import PolymerGas.Cluster.Series
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Evaluation at one for absolutely summable power series. The absolute bound
is applied to coefficients of the powers after the graph sums. -/

namespace PolymerGas.Cluster
open PowerSeries
noncomputable section

def mass (L : PowerSeries ℂ) := ∑' n, ‖coeff n L‖

def value (L : PowerSeries ℂ) := ∑' n, coeff n L

def Absolute (L : PowerSeries ℂ) := Summable (fun n => ‖coeff n L‖)

variable {L Q : PowerSeries ℂ}

theorem abs_mul (h : Absolute L) (hq : Absolute Q) : Absolute (L * Q) := by
  simp only [Absolute, coeff_mul]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => coeff n L) (g := fun n => coeff n Q) h hq

theorem value_mul (h : Absolute L) (hq : Absolute Q) : value (L * Q) = value L * value Q := by
  simp only [value, coeff_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => coeff n L) (g := fun n => coeff n Q) h hq).symm

private theorem conv_le (f g : ℕ → ℂ) (n : ℕ) :
    ‖∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2‖ ≤
      ∑ p ∈ Finset.antidiagonal n, ‖f p.1‖ * ‖g p.2‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact norm_mul_le _ _

private theorem conv_real (f g : ℕ → ℝ) (hf : Summable f) (hg : Summable g)
    (u : ℕ → ℝ) (hu : Summable u)
    (hle : ∀ n, u n ≤ ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) :
    (∑' n, u n) ≤ (∑' n, f n) * ∑' n, g n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.norm hg.norm]
  apply hu.tsum_le_tsum hle
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf.norm hg.norm).of_norm

private theorem abs_convolution (f g : ℕ → ℂ) (hf : Summable fun i => ‖f i‖)
    (hg : Summable fun i => ‖g i‖) :
    (∑' n : ℕ, ‖∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2‖) ≤
      (∑' i, ‖f i‖) * ∑' i, ‖g i‖ :=
  conv_real _ _ hf hg _ (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg)
    (conv_le f g)

theorem mass_mul (h : Absolute L) (hq : Absolute Q) : mass (L * Q) ≤ mass L * mass Q := by
  simp only [mass, coeff_mul]
  exact abs_convolution (fun n => coeff n L) (fun n => coeff n Q) h hq

theorem abs_power (h : Absolute L) (j : ℕ) :
    Absolute (L ^ j) ∧ value (L ^ j) = value L ^ j ∧ mass (L ^ j) ≤ mass L ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    have hz (n : ℕ) (hn : n ≠ 0) : coeff n (1 : PowerSeries ℂ) = 0 := by simp [coeff_one,hn]
    refine ⟨?_,?_,?_⟩
    · exact (summable_of_ne_finset_zero (s := {0}) (f := fun n => coeff n (1 : PowerSeries ℂ))
        (fun n hn => hz n (by simpa using hn))).norm
    · rw [value,tsum_eq_single 0 hz,coeff_zero_one]
    · rw [mass,tsum_eq_single 0 (fun n hn => by rw [hz n hn, norm_zero]),coeff_zero_one,norm_one]
  | succ j ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact ⟨abs_mul ih.1 h, by rw [value_mul ih.1 h, ih.2.1],
      (mass_mul ih.1 h).trans (mul_le_mul_of_nonneg_right ih.2.2
        (tsum_nonneg fun _ => norm_nonneg _))⟩

theorem exp_double_summable (h : Absolute L) :
    Summable (Function.uncurry (fun j n : ℕ => (j.factorial : ℂ)⁻¹ * coeff n (L ^ j))) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro j
    simp only [Function.uncurry_apply_pair, norm_mul, norm_inv, Complex.norm_natCast]
    exact Summable.mul_left _ (abs_power h j).1
  · refine (NormedSpace.expSeries_div_hasSum_exp (mass L)).summable.of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
    intro j
    simp only [Function.uncurry_apply_pair, norm_mul, norm_inv, Complex.norm_natCast,
      tsum_mul_left, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_power h j).2.2 (by positivity)

end
end PolymerGas.Cluster
