import PolymerGas.Cluster.Height
import Mathlib.Topology.Order.MonotoneConvergence

/-! The numerical recursion at the Kotecký–Preiss threshold. -/

namespace PolymerGas.Cluster
open Filter Topology
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

def KP : Prop :=
  ∀ x, ∑ y, ‖ζ x y‖ * ‖z y‖ * Real.exp (2 * a y) ≤ a x

def branch (x y : P) := ‖ζ x y‖ * ‖z y‖ * Real.exp (a y)

omit [Fintype P] in
theorem branch_nonneg (x y : P) : 0 ≤ branch ζ z a x y :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le

theorem kp_height (h : KP ζ z a) (n : ℕ) (x : P) :
    height (branch ζ z a) n x ≤ Real.exp (a x) := by
  refine height_bound _ a (branch_nonneg ζ z a) ?_ ?_ n x
  · intro y
    exact le_trans (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) (h y)
  · intro y
    simpa only [branch, two_mul, Real.exp_add, mul_assoc] using h y

def heightLimit (x : P) := ⨆ n, height (branch ζ z a) n x

theorem kp_limit (h : KP ζ z a) (x : P) :
    Tendsto (fun n => height (branch ζ z a) n x) atTop (𝓝 (heightLimit ζ z a x)) ∧
    ‖z x‖ * Real.exp (a x) * heightLimit ζ z a x ≤ ‖z x‖ * Real.exp (2 * a x) := by
  have hb (n : ℕ) := kp_height ζ z a h n x
  constructor
  · exact tendsto_atTop_ciSup (height_mono _ (branch_nonneg ζ z a) x)
      ⟨_, Set.forall_mem_range.mpr hb⟩
  · rw [two_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ciSup_le hb)
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

end
end PolymerGas.Cluster
