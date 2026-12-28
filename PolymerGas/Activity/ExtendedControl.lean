import PolymerGas.Activity.Control
import PolymerGas.Activity.AllWeights

/-! Apply the two complementary size estimates to both physical species. -/

namespace PolymerGas.Activity
open Cubical Quantum Gas Duality
open scoped Classical
noncomputable section

variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ} {β ε Jmin s : ℝ}
    (h : p+1+1+(q+1)+1 = D) (t u : ZMod M → ℝ)
    (J : (torus (ZMod N) D L).cell (p+1) → ℝ)
    (K : (torus (ZMod N) D L).cell (p+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell (p+1+1) → ZMod N → ℂ)

variable (hP : p+1+1 = (P : ℤ)) (hr : Extended N D P ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, ∑ j, ‖f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖g c j‖ ≤ s)

set_option maxHeartbeats 600000 in
include hP hr hJ hK hf hg in
theorem extended_control (ht : Durations m t β (duration ε Jmin))
    (hu : Durations m u β (duration ε Jmin)) :
    Control (primalGrid (ZMod N) D L) (TimeBlocks.balanced M m ht.blocks) false p
      (rawElectricZ t u J f) (N*ε) ∧
    Control (orientedGrid (ZMod N) D L) (TimeBlocks.balanced M m ht.blocks) true q
      (rawMagneticZ h t u K g P) (N*ε) := by
  have := hr.range
  constructor
  · exact fine_control (primalGrid (ZMod N) D L) false (p := p) J
      (fun c i => electric (Vpar (t i) (f c)))
      (fun _ => Function.bijective_id) hr (by omega) ht hu hJ
      (fun c => (slice_weights ht hr.source hr.slice_small (P-1) (f c) (hf c)).1)
  · let C := (matching (dual (ZMod N) D L) D (p+1+1) (q+1+1) (by omega)).symm
    let A := (matching (dual (ZMod N) D L) D (p+1+1+1) (q+1) (by omega)).symm
    exact fine_control (orientedGrid (ZMod N) D L) true (p := q) (fun a => K (A a))
      (fun c i => magnetic (Wperp (P-1) (u i) (g (C c))))
      (fun j => (gridCell (ZMod N) D L j).symm.bijective) hr (by omega) hu ht
      (fun a => hK (A a))
      (fun c => (slice_weights hu hr.source hr.slice_small (P-1) (g (C c)) (hg (C c))).2)

end
end PolymerGas.Activity
