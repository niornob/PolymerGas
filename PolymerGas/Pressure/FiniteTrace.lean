import PolymerGas.Pressure.ModeAnalytic

/-! The finite trace is jointly holomorphic in all complex sources. No smallness or positivity assumption enters. -/

namespace PolymerGas.Pressure
open Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (τ : ℂ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

theorem horizontal_diff (a : X.Col (p+1)) :
    Differentiable ℂ (fun s : Sources N (X.cell (p+1)) => horizontal X p τ K (clockSource s) a) := by
  unfold horizontal
  apply Differentiable.const_mul
  exact diff_product _ (fun b s => Vpar τ (clockSource s b) (a b)) (fun b _ => source_clock τ b (a b))

theorem vertical_diff (y : X.Col (p+1)) (n : X.Col p) :
    Differentiable ℂ (fun s : Sources N (X.cell (p+1)) => vertical X p τ J (shiftSource s) y n) := by
  unfold vertical
  apply Differentiable.const_mul
  exact diff_product _
    (fun b s => Wperp p τ (shiftSource s b) (X.d p n b + (-1 : ZMod N) ^ (p+1) * y b))
    (fun b _ => source_shift p τ b _)

def stepMatrix (s : Sources N (X.cell (p+1))) :=
  transfer X p τ J K (shiftSource s) (clockSource s)

theorem step_diff (a b : X.Col (p+1)) :
    Differentiable ℂ (fun s => stepMatrix X p τ J K s a b) := by
  simp only [stepMatrix,transfer_apply]
  refine (horizontal_diff X p τ K a).mul ?_
  apply Differentiable.fun_sum
  exact fun n _ => vertical_diff X p τ J (b-a) n

theorem power_diff (M : ℕ) (a b : X.Col (p+1)) :
    Differentiable ℂ (fun s => (stepMatrix X p τ J K s ^ M) a b) := by
  induction M generalizing a b with
  | zero =>
    simp only [pow_zero]
    exact differentiable_const _
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    apply Differentiable.fun_sum
    exact fun i _ => (ih a i).mul (step_diff X p τ J K i b)

def finiteTrace (M : ℕ) (s : Sources N (X.cell (p+1))) :=
  Matrix.trace ((stepMatrix X p τ J K s)^M)

theorem finite_trace_entire (M : ℕ) :
    Differentiable ℂ (finiteTrace X p τ J K M) := by
  unfold finiteTrace
  simp only [Matrix.trace,Matrix.diag_apply]
  apply Differentiable.fun_sum
  exact fun i _ => power_diff X p τ J K M i i

end
end PolymerGas.Pressure
