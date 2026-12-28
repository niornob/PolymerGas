import PolymerGas.Gas.Positive
import PolymerGas.Gas.Erase

/-! Removing a marked polymer bounds the absolute contribution, without
dividing by the partition function or by the activity of the mark. -/

namespace PolymerGas.Gas
open Contact
open scoped Classical
noncomputable section

variable {I J I' J' R : Type} [CommRing R] [Fintype I] [Fintype I']
  {G : Contact I} {H : Contact I'} {A : Matrix J I R} {B : Matrix J' I' R}
  (w : G.Polymer A → ℂ) (v : H.Polymer B → ℂ)
  [Fintype (G.Polymer A)] [Fintype (H.Polymer B)]
  [Fintype (G.Family A)] [Fintype (H.Family B)]

theorem marked_mass (a : G.Polymer A) :
    (∑ s : G.Family A, if a ∈ s.val then mass w s else 0) ≤ ‖w a‖ * positive w := by
  letI : Fintype {s : Finset (G.Polymer A) // Good allowed s} :=
    inferInstanceAs (Fintype (G.Family A))
  exact containing_le allowed w a

variable (f : G.Family A → H.Family B → ℂ)

omit [Fintype (H.Polymer B)] in
theorem marked_left (hf : Dominated w v f) (a : G.Polymer A) :
    (∑ s : G.Family A, ∑ t, if a ∈ s.val then ‖f s t‖ else 0) ≤
      ‖w a‖ * (positive w * positive v) := by
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (marked_mass w a) (positive_nonneg v))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [positive, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : a ∈ s.val
  · rw [if_pos h, if_pos h]
    exact hf s t
  · rw [if_neg h, if_neg h, zero_mul]

omit [Fintype (G.Polymer A)] in
theorem marked_right (hf : Dominated w v f) (b : H.Polymer B) :
    (∑ s, ∑ t : H.Family B, if b ∈ t.val then ‖f s t‖ else 0) ≤
      ‖v b‖ * (positive w * positive v) := by
  rw [Finset.sum_comm, mul_comm (positive w)]
  exact marked_left v w (fun t s => f s t)
    (fun t s => (hf s t).trans_eq (mul_comm _ _)) b

end
end PolymerGas.Gas
