import PolymerGas.Fourier

namespace PolymerGas.Duality

open ZMod
open scoped ZMod

variable {N : ℕ} [NeZero N]

theorem reflect_transform (f : ZMod N → ℂ) (k : ZMod N) :
    Fourier.transform N (fun x => f (-x)) k = Fourier.transform N f (-k) := by
  unfold Fourier.transform
  rw [ZMod.dft_comp_neg]
  simp only [Pi.smul_apply]

theorem reflected_twice (f : ZMod N → ℂ) (k : ZMod N) :
    Fourier.transform N (fun x => Fourier.transform N f (-x)) k = f k := by
  rw [reflect_transform, Fourier.transform_sq]
  simp

theorem twice_reflected (f : ZMod N → ℂ) (k : ZMod N) :
    Fourier.transform N (Fourier.transform N f) (-k) = f k := by
  rw [Fourier.transform_sq]
  simp

end PolymerGas.Duality
