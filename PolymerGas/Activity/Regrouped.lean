import PolymerGas.Activity.Stable

/-! Recover the correction directly from the gas, so the chosen logarithm is a function of its weights. -/

namespace PolymerGas.Activity
open Cluster
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {K : I → I → ℂ} {z : I → ℂ} {a : I → ℝ}
    {D L m : ℕ} {Z : ℂ}

def remainder (K : I → I → ℂ) (z : I → ℂ) (Z : ℂ) := Z / partition K z - 1

def regrouped (K : I → I → ℂ) (z : I → ℂ) (Z : ℂ) :=
  clusterLog K z + Complex.log (1 + remainder K z Z)

theorem Stable.expansion (h : Stable K z a D L m Z) (hl : errorBound D m L ≤ 1 / 2) :
    ‖remainder K z Z‖ ≤ errorBound D m L ∧
    Summable (fun n => ‖logCoeff K z n‖) ∧
    Summable (fun n => ‖logTerm (remainder K z Z) n‖) ∧
    HasSum (logTerm (remainder K z Z)) (Complex.log (1 + remainder K z Z)) ∧
    Complex.exp (regrouped K z Z) = Z ∧
    ‖regrouped K z Z‖ ≤ 2^(D+1)*(L:ℝ)^D*m + 1 := by
  obtain ⟨hb,_,R,hr,ha,hh,he,hn⟩ := h
  have heq : remainder K z Z = R := by
    unfold remainder
    rw [← he,Complex.exp_add,hb.2.2.1,(large_log (hr.trans hl)).2.2.2,
      mul_div_cancel_left₀ _ hb.2.2.2.1,add_sub_cancel_left]
  rw [regrouped,heq]
  exact ⟨hr,hb.2.1.norm,ha,hh,he,hn⟩

end
end PolymerGas.Activity
