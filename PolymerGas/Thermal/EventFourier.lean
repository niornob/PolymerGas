import PolymerGas.Gas.Local
import PolymerGas.Quantum.Twists

namespace PolymerGas.Thermal
open ZMod AddChar Quantum
noncomputable section

variable {N : ℕ} [NeZero N]

def eventCoeff (f : ZMod N → ℂ) (l : ZMod N) :=
  (N : ℂ)⁻¹ * ∑ j, f j * stdAddChar (-(j*l))

theorem coeff_sum (f : ZMod N → ℂ) (e : ZMod N) :
    ∑ l, eventCoeff f l * stdAddChar (e*l) = f e := by
  simp only [eventCoeff,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j l : ZMod N) : -(j*l) + e*l = (e-j)*l := by ring
  simp only [← map_add_eq_mul,h,← Finset.mul_sum]
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (N:ℂ)⁻¹ (f _),Fourier.delta,sub_eq_zero]
  simp

/-- The extra slab has no duration. Its raw coefficient is normalized
against the unrestricted test, even when f vanishes at zero. -/
theorem event_fourier (f : ZMod N → ℂ) (e : ZMod N) :
    Fourier.transform N (eventCoeff f) (-e) = f e / (Real.sqrt N : ℂ) := by
  rw [Fourier.transform_apply,div_eq_inv_mul]
  congr 1
  refine Eq.trans ?_ (coeff_sum f e)
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_neg,neg_neg,mul_comm l,mul_comm]

theorem event_raw (f : ZMod N → ℂ) (e : ZMod N) :
    Gas.coeff (eventCoeff f) e = f e * Gas.coeff (eventCoeff (fun _ => 1)) e := by
  rw [Gas.coeff,Gas.coeff,event_fourier,event_fourier]
  ring

theorem event_one (l : ZMod N) : eventCoeff (fun _ => 1) l = delta l := by
  have he (j : ZMod N) : -(j*l) = (-l)*j := by ring
  simp only [eventCoeff,one_mul,he,Fourier.delta,neg_eq_zero,delta]

theorem event_single (a l : ZMod N) :
    eventCoeff (fun j => if j = a then 1 else 0) l =
      (N : ℂ)⁻¹ * stdAddChar (-(a*l)) := by
  simp [eventCoeff]

end
end PolymerGas.Thermal
