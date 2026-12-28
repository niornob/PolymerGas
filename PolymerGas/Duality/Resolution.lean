import PolymerGas.Duality.Hermitian
import PolymerGas.Duality.JointBasis

/-! Resolution of the identity by the two species of measured syndromes. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

namespace SpatialPair

variable (P : SpatialPair X Y p s)

theorem D_one : P.D 1 = 1 := P.basis.exchange_one _

include P in
theorem electric_complete : ∑ a, electricOutcome X p a = 1 := by
  apply P.D_bijective.injective
  rw [map_sum, D_one, ← magnetic_complete Y s]
  apply Fintype.sum_equiv (Equiv.arrowCongr P.lower (Equiv.refl (ZMod N)))
  intro a
  exact P.D_electric a

include P in
theorem electric_product (a c : X.Col p) :
    electricOutcome X p a * electricOutcome X p c =
      if a = c then electricOutcome X p a else 0 := by
  apply P.D_bijective.injective
  rw [D_mul, D_electric, D_electric]
  have he : a ∘ P.lower.symm = c ∘ P.lower.symm ↔ a = c :=
    (Equiv.arrowCongr P.lower (Equiv.refl (ZMod N))).injective.eq_iff
  by_cases h : a = c
  · subst c
    simp [magnetic_product, D_electric]
  · have hn := mt he.mp h
    simp only [magnetic_product, if_neg hn, if_neg (Ne.symm hn), if_neg h, map_zero, ite_self]

include P in
theorem electric_adjoint (a : X.Col p) :
    (electricOutcome X p a)ᴴ = electricOutcome X p a := by
  apply P.D_bijective.injective
  rw [D_adjoint, D_electric, magnetic_adjoint]

end SpatialPair

def syndrome (X : Cellular (ZMod N)) (p : ℕ) (a : X.Col p) (b : X.Col (p+1+1)) :=
  electricOutcome X p a * magneticOutcome X p b

namespace SpatialPair

variable (P : SpatialPair X Y p s)

theorem D_syndrome (a : X.Col p) (b : X.Col (p+1+1)) :
    P.D (syndrome X p a b) = syndrome Y s (b ∘ P.upper.symm) (a ∘ P.lower.symm) :=
  P.D_joint a b

include P in
theorem syndrome_complete : ∑ a, ∑ b, syndrome X p a b = 1 := by
  simp only [syndrome, ← Finset.mul_sum, magnetic_complete, Matrix.mul_one, P.electric_complete]

include P in
theorem syndrome_adjoint (a : X.Col p) (b : X.Col (p+1+1)) :
    (syndrome X p a b)ᴴ = syndrome X p a b := by
  rw [syndrome, conjTranspose_mul, magnetic_adjoint, P.electric_adjoint]
  exact (outcomes_commute a b).symm.eq

include P in
theorem syndrome_product (a c : X.Col p) (b f : X.Col (p+1+1)) :
    syndrome X p a b * syndrome X p c f =
      if a = c ∧ b = f then syndrome X p a b else 0 := by
  unfold syndrome
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (magneticOutcome X p b),
    ← (outcomes_commute c b).eq, Matrix.mul_assoc (electricOutcome X p c),
    ← Matrix.mul_assoc, P.electric_product, magnetic_product]
  by_cases ha : a = c <;> by_cases hb : b = f <;> simp [ha,hb]

end SpatialPair
end
end PolymerGas.Duality
