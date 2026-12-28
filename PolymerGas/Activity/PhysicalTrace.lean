import PolymerGas.Activity.Physical
import PolymerGas.Activity.ClosedGas

/-! The large-volume cutoff is independent of the mesh and the arrays. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas Quantum Filter
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

set_option maxHeartbeats 600000 in
theorem physical_stable (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s)
    (hL : errorBound D m L ≤ 1 / 2) :
    let T := TimeBlocks.balanced M m hM
    Stable (pairKernel h (by omega) T N L)
      (Sum.elim (traceE (β/M) J f) (traceM h (β/M) K g))
      (Sum.elim siteSize siteSize) D L m
      (normalized (productDual (torus (ZMod N) D L) M) k 0 0
        (physicalW K g M (β/M)) (physicalV J f M (β/M))) := by
  obtain ⟨hw,hv⟩ := physical_zero J K f g hr hm hM hf hg hs
  rw [normalized_rosters h _ _ (TimeBlocks.balanced M m hM) hw hv]
  exact raw_stable h J K f g hr hm hM hJ hK hf hg hs hL

theorem trace_nonzero (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s)
    (hL : errorBound D m L ≤ 1 / 2) :
    Matrix.trace ((transfer (torus (ZMod N) D L) (k+1) (↑(β/M : ℝ))
      (fun a => J a) (fun a => K a) g f) ^ M) ≠ 0 := by
  let q : ℤ := (D : ℤ) - k - 4
  have h : (k : ℤ)+1+1+(q+1)+1 = D := by unfold q; omega
  have hn := (physical_stable h J K f g hr hm hM hJ hK hf hg hs hL).2.1
  rw [trace_partition]
  exact partition_nonzero_of_normalized (torus (ZMod N) D L) M k
    (physicalW K g M (β/M)) (physicalV J f M (β/M)) hn

omit [NeZero M] [NeZero L] in
theorem eventually_trace_nonzero (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L] (M : ℕ) [NeZero M],
    ∀ (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)
    (_ : m ≤ M)
    (_ : ∀ a, Jmin ≤ J a) (_ : ∀ a, Jmin ≤ K a)
    (_ : ∀ c, f c 0 = 0) (_ : ∀ c, g c 0 = 0)
    (_ : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s),
    Matrix.trace ((transfer (torus (ZMod N) D L) (k+1) (↑(β/M : ℝ))
      (fun a => J a) (fun a => K a) g f) ^ M) ≠ 0 := by
  filter_upwards [eventually_small D m] with L hL
  intro _ M _ J K f g hM hJ hK hf hg hs
  exact trace_nonzero J K f g hr hm hM hJ hK hf hg hs hL.le

end
end PolymerGas.Activity
