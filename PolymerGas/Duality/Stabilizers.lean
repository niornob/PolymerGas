import PolymerGas.Duality.WeylExchange
import PolymerGas.Duality.Pair

/-! The two incidence identities make the stabilizer exchange exact. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

theorem stars_commute (a b : X.cell p) :
    Commute (Quantum.star X p a) (Quantum.star X p b) := by
  unfold Quantum.star
  change shift _ * shift _ = shift _ * shift _
  rw [← shift_add, ← shift_add]
  exact congrArg shift (add_comm _ _)

theorem plaquettes_commute (a b : X.cell (p+1+1)) :
    Commute (plaquette X p a) (plaquette X p b) := by
  unfold plaquette
  change clock _ * clock _ = clock _ * clock _
  rw [← clock_add, ← clock_add]
  exact congrArg clock (add_comm _ _)

namespace SpatialPair
variable (P : SpatialPair X Y p s)

def D : Op N (X.cell (p+1)) →ₗ[ℂ] Op N (Y.cell (s+1)) :=
  operatorMap P.middle (p+1) (s+1) N

theorem D_star (a : X.cell p) :
    P.D (Quantum.star X p a) = plaquette Y s (P.lower a) := by
  rw [D, Quantum.star, operator_shift, plaquette]
  apply congrArg clock
  funext j
  obtain ⟨i,rfl⟩ := P.middle.surjective j
  rw [labels, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, ← mul_assoc,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, star_exponent, plaquette_exponent,
    P.lower_inc]

theorem D_plaquette (c : X.cell (p+1+1)) :
    P.D (plaquette X p c) = Quantum.star Y s (P.upper c) := by
  rw [D, plaquette, operator_clock, Quantum.star]
  apply congrArg shift
  funext j
  obtain ⟨i,rfl⟩ := P.middle.surjective j
  rw [labels, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, star_exponent,
    plaquette_exponent, P.upper_inc]

end SpatialPair
end
end PolymerGas.Duality
