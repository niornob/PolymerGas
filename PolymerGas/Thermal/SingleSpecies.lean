import PolymerGas.Thermal.Events

namespace PolymerGas.Thermal
open scoped Classical
noncomputable section

open Quantum Matrix Duality

variable {N p s : ℕ} [NeZero N] {X Y : Cellular (ZMod N)}

theorem electric_event_wave (A : Set (X.Col p)) (j : X.Col (p+1))
    (hj : starLabel X p j ∈ A) :
    event X p {z | z.1 ∈ A} *ᵥ wave j = wave j := by
  have he (a : X.Col p) :
      (∑ b, if a ∈ A then syndrome X p a b else 0) =
        if a ∈ A then electricOutcome X p a else 0 := by
    by_cases ha : a ∈ A
    · simp only [ha,if_true,syndrome,← Finset.mul_sum,magnetic_complete,mul_one]
    · simp [ha]
  simp only [event,Set.mem_setOf_eq,he,Matrix.sum_mulVec]
  rw [Finset.sum_eq_single (starLabel X p j)]
  · rw [if_pos hj,electric_wave,if_pos rfl]
  · intro a _ ha
    split
    · rw [electric_wave,if_neg (Ne.symm ha)]
    · rw [zero_mulVec]
  · simp

theorem magnetic_event_basis (P : SpatialPair X Y p s)
    (B : Set (X.Col (p+1+1))) (u : X.Col (p+1)) (hu : X.d (p+1) u ∈ B) :
    event X p {z | z.2 ∈ B} *ᵥ Pi.single u 1 = Pi.single u 1 := by
  have he (b : X.Col (p+1+1)) :
      (∑ a, if b ∈ B then syndrome X p a b else 0) =
        if b ∈ B then magneticOutcome X p b else 0 := by
    by_cases hb : b ∈ B
    · simp only [hb,if_true,syndrome,← Finset.sum_mul,P.electric_complete,one_mul]
    · simp [hb]
  rw [event,Finset.sum_comm]
  simp only [Set.mem_setOf_eq,he,Matrix.sum_mulVec]
  rw [Finset.sum_eq_single (X.d (p+1) u)]
  · rw [if_pos hu,magnetic_basis,if_pos rfl]
  · intro b _ hb
    split
    · rw [magnetic_basis,if_neg (Ne.symm hb)]
    · rw [zero_mulVec]
  · simp

end
end PolymerGas.Thermal
