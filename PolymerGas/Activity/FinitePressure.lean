import PolymerGas.Activity.Origin
import PolymerGas.Activity.Density

/-! Extended defects. A single volume cutoff controls the chosen logarithm at every finite mesh. -/

namespace PolymerGas.Activity
open Cubical Filter ComplexConjugate
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin B s : ℝ}
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def finitePressure (T : TimeBlocks M m) (β : ℝ) :=
  reduced (q := (D:ℤ)-k-4) (by omega) J K f g T β

omit [NeZero M] [NeZero L] in
theorem extended_pressure (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hB : Jmin ≤ B) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M],
    ∀ (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)
    (hM : m ≤ M)
    (_ : ∀ a, Jmin ≤ J a ∧ J a ≤ B) (_ : ∀ a, Jmin ≤ K a ∧ K a ≤ B)
    (_ : ∀ c, f c 0 = 0) (_ : ∀ c, g c 0 = 0)
    (_ : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s),
    let T := TimeBlocks.balanced M m hM
    let P := finitePressure J K f g T β
    let Z := neutralTrace (torus (ZMod N) D L) k M β J K g f
    let C := pressureCost N D k m β B s
    (finitePressure J K 0 0 T β).im = 0 ∧
    Complex.exp ((L:ℂ)^D * P) = Z ∧ ‖P‖ ≤ C ∧ Real.exp (-(C * (L:ℝ)^D)) ≤ ‖Z‖ := by
  filter_upwards [eventually_small D m] with L hl
  intro _ M _ J K f g hM hJ hK hf hg hs
  have h : (k : ℤ)+1+1+(((D:ℤ)-k-4)+1)+1 = D := by omega
  constructor
  · have hh := origin_real h J K hr hm hM (fun i => (hJ i).1) (fun i => (hK i).1) hl.le
    apply Complex.conj_eq_iff_im.mp
    rw [finitePressure,reduced,map_div₀,map_pow,map_natCast,Complex.conj_eq_iff_im.mpr hh]
  · exact density_control h J K f g hr hm hM (fun i => (hJ i).1) (fun i => (hK i).1) hf hg hs
      hB (fun i => (hJ i).2) (fun i => (hK i).2) hl.le

end
end PolymerGas.Activity
