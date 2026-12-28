import PolymerGas.Duality.WeylExchange
import PolymerGas.Duality.Weights

/-! Signs of individual source modes, including the zero mode. -/
namespace PolymerGas.Duality
open Quantum ZMod
noncomputable section

variable {N : ℕ} [NeZero N] {I J : Type} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (p s : ℕ)

theorem labels_single (i : I) (n : ZMod N) :
    labels e (p+1) (n.val • Pi.single i 1) =
      (signIndex p N n).val • (Pi.single (e i) 1 : J → ZMod N) := by
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  by_cases h : k = i
  · subst k
    simp only [labels, Equiv.symm_apply_apply, Pi.smul_apply, Pi.single_eq_same,
      nsmul_eq_mul, natCast_zmod_val, mul_one]
    rfl
  · simp [labels, h]

variable [Fintype I] [Fintype J]

theorem local_X (i : I) (n : ZMod N) :
    operatorMap e (p+1) (s+1) N (shift (Pi.single i 1) ^ n.val) =
      clock (Pi.single (e i) 1) ^ (signIndex p N n).val := by
  rw [shift_pow, operator_shift, clock_pow, labels_single]

theorem local_Z (i : I) (n : ZMod N) :
    operatorMap e (p+1) (s+1) N (clock (Pi.single i 1) ^ n.val) =
      shift (Pi.single (e i) 1) ^ (signIndex s N n).val := by
  rw [clock_pow, operator_clock, shift_pow, labels_single]

end
end PolymerGas.Duality
