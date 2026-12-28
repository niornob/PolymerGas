import PolymerGas.Point.GridModes
import PolymerGas.Point.ModeMass

/-! Swapping couplings and sources on complementary cells preserves the joint source norm. -/

namespace PolymerGas.Point
open Quantum Duality Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R D L
local notation "Y" => dualGrid R D L
variable {p s : ℕ}

def mirrorJ (hd : p+1+(s+1) = D) (K : (X).cell (p+1+1) → ℝ) : (X).cell s → ℝ :=
  gridPull s (K ∘ (gridPair N D L p s hd).upper.symm)

def mirrorK (hd : p+1+(s+1) = D) (J : (X).cell p → ℝ) : (X).cell (s+1+1) → ℝ :=
  gridPull (s+1+1) (J ∘ (gridPair N D L p s hd).lower.symm)

def mirrorG (hd : p+1+(s+1) = D) (f : (X).cell (p+1) → ZMod N → ℂ) :=
  gridModes (s+1) ((gridPair N D L p s hd).dualG f)

def mirrorF (hd : p+1+(s+1) = D) (g : (X).cell (p+1) → ZMod N → ℂ) :=
  gridModes (s+1) ((gridPair N D L p s hd).dualH g)

def originalCell (hd : p+1+(s+1) = D) (b : (X).cell (s+1)) :=
  (gridPair N D L p s hd).middle.symm (gridCell R D L (s+1) b)

omit [NeZero N] in
theorem mirror_g_zero (hd : p+1+(s+1) = D) (f : (X).cell (p+1) → ZMod N → ℂ)
    (hf : ∀ b, f b 0 = 0) (b : (X).cell (s+1)) : mirrorG hd f b 0 = 0 := by
  change f (originalCell hd b) (signIndex s N (cellMode N b 0)) = 0
  rw [cell_mode_zero,sign_mode_zero,hf]

omit [NeZero N] in
theorem mirror_f_zero (hd : p+1+(s+1) = D) (g : (X).cell (p+1) → ZMod N → ℂ)
    (hg : ∀ b, g b 0 = 0) (b : (X).cell (s+1)) : mirrorF hd g b 0 = 0 := by
  change g (originalCell hd b) (signIndex p N (cellMode N b 0)) = 0
  rw [cell_mode_zero,sign_mode_zero,hg]

theorem mirror_mass (hd : p+1+(s+1) = D) (g f : (X).cell (p+1) → ZMod N → ℂ)
    (b : (X).cell (s+1)) :
    (∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖mirrorG hd f b j‖ + ‖mirrorF hd g b j‖)) =
    ∑ j ∈ Finset.univ.erase (0 : ZMod N),
      (‖g (originalCell hd b) j‖ + ‖f (originalCell hd b) j‖) := by
  let σ (n : ℕ) := (cellMode N b).trans (signIndex n N)
  have hz (n : ℕ) : σ n 0 = 0 := by
    change signIndex n N (cellMode N b 0) = 0
    rw [cell_mode_zero,sign_mode_zero]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,add_comm]
  exact congrArg₂ (· + ·) (mode_mass (σ p) (hz p) (g (originalCell hd b)))
    (mode_mass (σ s) (hz s) (f (originalCell hd b)))

end
end PolymerGas.Point
