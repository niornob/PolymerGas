import PolymerGas.Activity.TraceGas
import PolymerGas.Activity.RawStable

/-! Nonzero denominators for both orientations of the transfer weights. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas Quantum
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def physicalW (M : ℕ) [NeZero M] (τ : ℝ) :=
  Trace.W (torus (ZMod N) D L) (k+1) M τ (fun a => K a) g

def physicalV (M : ℕ) [NeZero M] (τ : ℝ) :=
  Trace.V (torus (ZMod N) D L) (k+1) M τ (fun a => J a) f

theorem physical_zero (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s) :
    (∀ i, physicalW K g M (β/M) i 0 ≠ 0) ∧
    (∀ i, Fourier.transform N (physicalV J f M (β/M) i) 0 ≠ 0) := by
  have ht := equal_steps hr.duration_pos hr.cold hm hM
  have hl (c) := source_pair (g c) (f c) (hg c) (hf c) (hs c)
  have he : Real.exp ((β/M)*s) - 1 < 1 := lt_of_le_of_lt
    (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ht.le 0) hr.source)) le_rfl)
    hr.slice_small
  constructor
  · rintro (⟨i,c⟩|⟨i,c⟩)
    · exact (vertical_zero (N := N) (β/M : ℝ) (K c)).1
    · exact (magnetic_coefficients (k+1) (g c) (ht.nonneg 0) (hl c).1 he).1
  · rintro (⟨i,c⟩|⟨i,c⟩)
    · exact (horizontal_coefficients (f c) (ht.nonneg 0) (hl c).2 he).1
    · exact (vertical_zero (N := N) (β/M : ℝ) (J c)).2

end
end PolymerGas.Activity
