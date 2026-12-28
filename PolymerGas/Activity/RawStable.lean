import PolymerGas.Activity.ExtendedControl
import PolymerGas.Activity.Stable
import PolymerGas.Activity.ClusterBounds

/-! A convergent expansion at the physical equal-step weights. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

set_option maxHeartbeats 600000 in
theorem raw_stable (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s)
    (hL : errorBound D m L ≤ 1 / 2) :
    let T := TimeBlocks.balanced M m hM
    Stable (pairKernel h (by omega) T N L)
      (Sum.elim (traceE (β/M) J f) (traceM h (β/M) K g))
      (Sum.elim siteSize siteSize) D L m (fullGas h (rawTraceE (β/M) J f) (rawTraceM h (β/M) K g) T) := by
  have ht := equal_steps hr.duration_pos hr.cold hm hM
  have hl (c) := source_pair (g c) (f c) (hg c) (hf c) (hs c)
  obtain ⟨he,hv⟩ := extended_control h _ _ J K f g (by omega) hr hJ hK
    (fun c => (hl c).2) (fun c => (hl c).1) ht ht
  have ee : rawElectricZ (M := M) (fun _ => β/M) (fun _ => β/M) J f = rawTraceE (β/M) J f :=
    funext (rawElectricZ_eq _ _ _)
  have em : rawMagneticZ (M := M) h (fun _ => β/M) (fun _ => β/M) K g (k+2) =
      rawTraceM h (β/M) K g := funext (rawMagneticZ_eq _ _ _ _)
  rw [ee] at he
  rw [em] at hv
  have := hr.range
  exact controlled_gas h (by omega) _ _ hr.small.1 hr.small.2 he hv hL (by omega)

end
end PolymerGas.Activity
