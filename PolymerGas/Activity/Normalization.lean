import PolymerGas.Activity.FlatCount
import PolymerGas.Activity.ZeroProduct
import PolymerGas.Activity.TraceGas

/-! The flat cochain multiplicity cancels every vertical Fourier denominator. -/

namespace PolymerGas.Activity
open Spacetime Quantum Gas
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (k M : ℕ) [NeZero M] (β : ℝ)
    (J : X.cell ((k:ℤ)+1) → ℝ) (K : X.cell ((k:ℤ)+1+1+1) → ℝ)
    (g f : X.cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def factor :=
  prefactor (Trace.W X (k+1) M (↑(β/M : ℝ)) (fun a => K a) g)
    (Trace.V X (k+1) M (↑(β/M : ℝ)) (fun a => J a) f) *
    (Nat.card (LinearMap.ker ((product X M).d ((k:ℤ)+1))) : ℂ)

theorem normalization :
    factor X k M β J K g f =
    (Nat.card (Cohomology X ((k:ℤ)+1)) : ℂ) *
      Complex.exp ((β:ℂ) * ((∑ a, J a : ℝ) + (∑ c, K c : ℝ))) *
      ∏ b, (zeroMode (β/M) (g b) * zeroMode (β/M) (f b)) ^ M := by
  rw [factor,flat_count,Nat.cast_mul,Nat.cast_pow,mul_left_comm,mul_assoc
    (Nat.card (Cohomology X ((k:ℤ)+1)) : ℂ)]
  exact congrArg ((Nat.card (Cohomology X ((k:ℤ)+1)) : ℂ) * ·)
    (prefactor_power X (k+1) M J K g f β)

def neutralGas :=
  normalized (productDual X M) k 0 0
    (Trace.W X (k+1) M (↑(β/M : ℝ)) (fun a => K a) g)
    (Trace.V X (k+1) M (↑(β/M : ℝ)) (fun a => J a) f)

def neutralTrace :=
  Matrix.trace ((transfer X (k+1) (↑(β/M : ℝ)) (fun a => J a) (fun a => K a) g f) ^ M)

theorem gas_ratio :
    neutralGas X k M β J K g f = neutralTrace X k M β J K g f / factor X k M β J K g f := by
  rw [neutralGas,normalized,map_zero,neutralTrace,trace_partition]
  rfl

end
end PolymerGas.Activity
