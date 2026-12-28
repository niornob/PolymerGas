import PolymerGas.Pressure.QuantumLimit
import PolymerGas.Thermal.Sandwich

namespace PolymerGas.Thermal
open Matrix NormedSpace Quantum Pressure Filter Topology
open scoped Classical Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)

def halfZ (t : ℂ) := exp ((-(t/2)) • Hz X p K f)
def fullX (t : ℂ) := exp ((-t) • Hx X p J g)
def symStep (t : ℂ) := halfZ X p K f t * fullX X p J g t * halfZ X p K f t

theorem transfer_half (t : ℂ) :
    transfer X p t J K g f = halfZ X p K f t ^ 2 * fullX X p J g t := by
  unfold halfZ fullX transfer
  rw [sq,← NormedSpace.exp_add_of_commute (Commute.refl _),← add_smul,show -(t/2) + -(t/2) = -t by ring]

theorem half_cancel (t : ℂ) : halfZ X p K f (-t) * halfZ X p K f t = 1 := by
  unfold halfZ
  rw [neg_div,neg_neg,← NormedSpace.exp_add_of_commute (Commute.refl _ |>.smul_left (t/2) |>.smul_right (-(t/2))),
    ← add_smul,add_neg_cancel,zero_smul,exp_zero]

theorem sym_power (t : ℂ) (m : ℕ) :
    symStep X p J K g f t ^ m =
      halfZ X p K f (-t) * transfer X p t J K g f ^ m * halfZ X p K f t := by
  rw [transfer_half,mul_assoc,← sandwich_pow,← mul_assoc,half_cancel,one_mul]
  rfl

theorem sym_trace (t : ℂ) (m : ℕ) :
    trace (symStep X p J K g f t ^ m) = trace (transfer X p t J K g f ^ m) := by
  rw [sym_power,trace_mul_comm,← mul_assoc]
  have h := half_cancel X p K f (-t)
  rw [neg_neg] at h
  rw [h,one_mul]

/-- At the measurement cut only the z exponential is split. -/
theorem marked_trace (t : ℂ) (F : Op N (X.cell (p+1))) (n : ℕ) :
    trace (F * symStep X p J K g f t ^ (n+1)) =
      trace (halfZ X p K f t * F * halfZ X p K f t * fullX X p J g t *
        transfer X p t J K g f ^ n) := by
  rw [transfer_half]
  exact cut_trace _ _ _ _

end
end PolymerGas.Thermal
