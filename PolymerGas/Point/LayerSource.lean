import PolymerGas.Point.Active
import PolymerGas.Gas.Phases
import PolymerGas.Quantum.Kernels

/-! A clock insertion multiplies by a character of the current basis state. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]
    (t : ℂ) (g : I → ZMod N → ℂ)

def exponent (a : I → Insertion N) : I → ZMod N := fun i => -power (a i)

def sourceWeight (a : I → Insertion N) := ∏ i, amplitude t (g i) (a i)

theorem clock_layer (s : I → ZMod N) :
    (∏ i, Vpar t (g i) (s i)) =
      ∑ a : I → Insertion N, sourceWeight t g a * stdAddChar (s ⬝ᵥ exponent a) := by
  simp_rw [← insertion_sum]
  rw [Fintype.prod_sum (fun i a => amplitude t (g i) a * stdAddChar (-s i * power a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,sourceWeight,dotProduct]
  simp only [exponent,mul_neg,neg_mul]
  rw [Gas.char_sum]

end
end PolymerGas.Point
