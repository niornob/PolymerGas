import PolymerGas.Duality.Resolution

namespace PolymerGas.Thermal

open PolymerGas.Duality Matrix
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
variable (P : SpatialPair X Y p s)

def event (X : Cellular (ZMod N)) (p : ℕ)
    (E : Set (X.Col p × X.Col (p+1+1))) :=
  ∑ a, ∑ b, if (a,b) ∈ E then syndrome X p a b else 0

include P in
theorem event_univ :
    event X p Set.univ = 1 := by
  simp only [event, Set.mem_univ, if_true]
  exact P.syndrome_complete

include P in
theorem event_adjoint
    (E : Set (X.Col p × X.Col (p+1+1))) :
    (event X p E)ᴴ = event X p E := by
  simp only [event,Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp only [P.syndrome_adjoint,Matrix.conjTranspose_zero]

include P in
theorem event_outcome (E : Set (X.Col p × X.Col (p+1+1))) (a : X.Col p) (b : X.Col (p+1+1)) :
    event X p E * syndrome X p a b = if (a,b) ∈ E then syndrome X p a b else 0 := by
  rw [event,Finset.sum_mul,Finset.sum_eq_single a]
  · rw [Finset.sum_mul,Finset.sum_eq_single b]
    · simp [ite_mul,P.syndrome_product]
    · intro c _ hc
      simp [ite_mul,P.syndrome_product,hc]
    · simp
  · intro c _ hc
    simp [Finset.sum_mul,ite_mul,P.syndrome_product,hc]
  · simp

include P in
theorem event_mul
    (E G : Set (X.Col p × X.Col (p+1+1))) :
    event X p E * event X p G = event X p (E ∩ G) := by
  conv_lhs => rhs; unfold event
  conv_rhs => unfold event
  simp only [Finset.mul_sum,mul_ite,mul_zero,event_outcome P,Set.mem_inter_iff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (a,b) ∈ E <;> simp [h]

theorem event_empty :
    event X p (∅ : Set (X.Col p × X.Col (p+1+1))) = 0 := by
  simp [event]

end
end PolymerGas.Thermal
