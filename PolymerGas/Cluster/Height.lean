import PolymerGas.Gas.Mixed
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PolymerGas.Cluster

variable {P : Type} [Fintype P]

noncomputable def height (K : P → P → ℝ) : ℕ → P → ℝ
  | 0, _ => 1
  | n + 1, x => Real.exp (∑ y, K x y * height K n y)

theorem height_bound (K : P → P → ℝ) (a : P → ℝ)
    (hk : ∀ x y, 0 ≤ K x y) (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, ∑ y, K x y * Real.exp (a y) ≤ a x)
    (n : ℕ) (x : P) : height K n x ≤ Real.exp (a x) := by
  have hgen : ∀ n x, height K n x ≤ Real.exp (a x) := by
    intro n
    induction n with
    | zero => intro x; exact Real.one_le_exp_iff.mpr (ha x)
    | succ n ih =>
        intro x
        rw [height]
        apply Real.exp_le_exp.mpr
        calc
          (∑ y, K x y * height K n y) ≤ ∑ y, K x y * Real.exp (a y) := by
            apply Finset.sum_le_sum
            intro y hy
            exact mul_le_mul_of_nonneg_left (ih y) (hk x y)
          _ ≤ a x := hb x
  exact hgen n x

private theorem height_step (K : P → P → ℝ)
    (hk : ∀ x y, 0 ≤ K x y) : ∀ n x, height K n x ≤ height K (n + 1) x := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [height]
      apply Real.one_le_exp_iff.mpr
      simpa [height] using (Finset.sum_nonneg fun y hy => by simpa using hk x y)
  | succ n ih =>
      intro x
      rw [height]
      rw [height]
      apply Real.exp_le_exp.mpr
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (ih y) (hk x y)

theorem height_mono (K : P → P → ℝ) (hk : ∀ x y, 0 ≤ K x y) (x : P) :
    Monotone (fun n => height K n x) := by
  intro n m hnm
  induction hnm with
  | refl => exact le_rfl
  | @step m hnm ih =>
      exact ih.trans (height_step K hk m x)

end PolymerGas.Cluster
