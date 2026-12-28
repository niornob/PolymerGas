import PolymerGas.Gas.Resolved
import Mathlib.Analysis.Normed.Ring.Finite

/-! Termwise bounds retain the exclusion within each species. -/

namespace PolymerGas.Gas
open Contact
open scoped Classical
noncomputable section

theorem absolute_double {S T : Type} [Fintype S] [Fintype T]
    (f : S → T → ℂ) (g : S → ℝ) (h : T → ℝ)
    (bound : ∀ s t, ‖f s t‖ ≤ g s * h t) :
    (∑ s, ∑ t, ‖f s t‖) ≤ (∑ s, g s) * ∑ t, h t := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => bound s t

theorem norm_double {S T : Type} [Fintype S] [Fintype T]
    (f : S → T → ℂ) (g : S → ℝ) (h : T → ℝ)
    (bound : ∀ s t, ‖f s t‖ ≤ g s * h t) :
    ‖∑ s, ∑ t, f s t‖ ≤ (∑ s, g s) * ∑ t, h t := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (absolute_double f g h bound))
  exact Finset.sum_le_sum fun s _ => norm_sum_le _ _

variable {I J I' J' R : Type} [CommRing R] [Fintype I] [Fintype I']
  {G : Contact I} {H : Contact I'} {A : Matrix J I R} {B : Matrix J' I' R}
  (w : G.Polymer A → ℂ) (v : H.Polymer B → ℂ)

def mass (s : G.Family A) : ℝ := ∏ i ∈ s.val, ‖w i‖

theorem mass_nonneg (s : G.Family A) : 0 ≤ mass w s :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

def Dominated (f : G.Family A → H.Family B → ℂ) : Prop :=
  ∀ s t, ‖f s t‖ ≤ mass w s * mass v t

variable [Fintype (G.Family A)] [Fintype (H.Family B)]

def positive : ℝ := ∑ s, mass w s

theorem one_le_positive : 1 ≤ positive w := by
  let e : G.Family A := ⟨∅, by simp⟩
  have he : mass w e = 1 := by simp [mass, e]
  rw [← he]
  exact Finset.single_le_sum (fun s _ => mass_nonneg w s) (Finset.mem_univ e)

theorem positive_nonneg : 0 ≤ positive w := le_trans zero_le_one (one_le_positive w)

theorem dominated_le (f : G.Family A → H.Family B → ℂ) (hf : Dominated w v f) :
    ‖∑ s, ∑ t, f s t‖ ≤ positive w * positive v :=
  norm_double f (mass w) (mass v) hf

end
end PolymerGas.Gas
