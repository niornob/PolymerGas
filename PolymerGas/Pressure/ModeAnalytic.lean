import PolymerGas.Pressure.Sources
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Each source coordinate is complex linear, so its character polynomial and its exponential are entire. -/

namespace PolymerGas.Pressure
open Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

theorem source_mode (side : Mode N → Mode N ⊕ Mode N) (i : I) (j : ZMod N) :
    Differentiable ℂ (fun s : Sources N I => readMode side s i j) := by
  by_cases hj : j ≠ 0
  · simp only [readMode,dif_pos hj]
    let p : SiteModes N →L[ℂ] ℂ := PiLp.proj 1 _ (side ⟨j,hj⟩)
    let e : Sources N I →L[ℂ] SiteModes N := ContinuousLinearMap.proj i
    exact (p.comp e).differentiable
  · simp only [readMode,dif_neg hj]
    exact differentiable_const _

theorem source_polynomial (side : Mode N → Mode N ⊕ Mode N) (i : I) (j : ZMod N) :
    Differentiable ℂ (fun s : Sources N I => modes (readMode side s i) j) := by
  unfold modes
  apply Differentiable.fun_sum
  intro k _
  exact (source_mode side i k).mul_const _

theorem source_clock (τ : ℂ) (i : I) (x : ZMod N) :
    Differentiable ℂ (fun s : Sources N I => Vpar τ (clockSource s i) x) :=
  ((source_polynomial Sum.inr i x).const_mul τ).cexp

theorem source_shift (p : ℕ) (τ : ℂ) (i : I) (x : ZMod N) :
    Differentiable ℂ (fun s : Sources N I => Wperp p τ (shiftSource s i) x) := by
  unfold Wperp
  apply Differentiable.fun_sum
  intro k _
  simp only [div_eq_mul_inv]
  apply Differentiable.mul_const
  apply Differentiable.mul_const
  exact ((source_polynomial Sum.inl i k).const_mul τ).cexp

theorem diff_product {E A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : Finset A) (f : A → E → ℂ) (hf : ∀ a ∈ t, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun s => ∏ a ∈ t, f a s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

end
end PolymerGas.Pressure
