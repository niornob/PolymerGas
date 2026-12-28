import PolymerGas.Thermal.Events
import PolymerGas.Duality.CodeProjection

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s)
    (R : X.Col p → X.Col (p+1+1) → Op N (X.cell (p+1)))
    (U V : Op N (X.cell (p+1)))

/-- The correction is controlled by the original joint projector on the
right. This defines an operator on the entire physical space. -/
def dress (X : Cellular (ZMod N)) (p : ℕ)
    (R : X.Col p → X.Col (p+1+1) → Op N (X.cell (p+1))) (U : Op N (X.cell (p+1))) :=
  ∑ a, ∑ b, (R a b)ᴴ * U * R a b * syndrome X p a b

include P

theorem dress_sector (a : X.Col p) (b : X.Col (p+1+1)) :
    dress X p R U * syndrome X p a b = (R a b)ᴴ * U * R a b * syndrome X p a b := by
  rw [dress,Finset.sum_mul,Finset.sum_eq_single a]
  · rw [Finset.sum_mul,Finset.sum_eq_single b]
    · rw [Matrix.mul_assoc,P.syndrome_product,if_pos ⟨rfl,rfl⟩]
    · intro j _ hj
      rw [Matrix.mul_assoc,P.syndrome_product,if_neg (fun h => hj h.2),mul_zero]
    · simp
  · intro i _ hi
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.mul_assoc,P.syndrome_product,if_neg (fun h => hi h.1),mul_zero]
  · simp

theorem sector_ext {A B : Op N (X.cell (p+1))}
    (h : ∀ a b, A * syndrome X p a b = B * syndrome X p a b) : A = B := by
  calc
    A = A * (∑ a, ∑ b, syndrome X p a b) := by rw [P.syndrome_complete,mul_one]
    _ = B * (∑ a, ∑ b, syndrome X p a b) := by simp only [Finset.mul_sum,h]
    _ = B := by rw [P.syndrome_complete,mul_one]

theorem dress_agree (E : Set (X.Col p × X.Col (p+1+1)))
    (hr : ∀ a b, (a,b) ∈ E → ∀ v, R a b *ᵥ (syndrome X p a b *ᵥ v) ∈ code X p)
    (hu : ∀ v ∈ code X p, U *ᵥ v = V *ᵥ v) :
    dress X p R U * event X p E = dress X p R V * event X p E := by
  apply sector_ext P
  intro a b
  rw [Matrix.mul_assoc,Matrix.mul_assoc,event_outcome P]
  split
  · next h =>
    rw [dress_sector P,dress_sector P]
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [← mulVec_mulVec,hu _ (hr a b h _)]
  · rw [mul_zero,mul_zero]

end
end PolymerGas.Thermal
