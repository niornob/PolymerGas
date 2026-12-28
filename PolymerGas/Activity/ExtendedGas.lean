import PolymerGas.Activity.Suppression

/-! Extended defects, with both source arrays indexed on the original
spatial P-cells. The two time-step arrays share the block partition. -/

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

def electricZ (x : Electric T N D L p) :=
  fineWeight (X := torus (ZMod N) D L) (p := p)
    (fun c i => electric (Vpar (t i) (f c))) false u J x.val

def magneticZ (P : ℕ) (y : Magnetic T N D L q) :=
  fineWeight (X := dualGrid (ZMod N) D L) (p := q)
    (fun c i => magnetic (Wperp (P-1) (u i)
      (g ((matching (dual (ZMod N) D L) D (p+1+1) (q+1+1) (by omega)).symm c))))
    true t (fun a => K ((matching (dual (ZMod N) D L) D (p+1+1+1) (q+1) (by omega)).symm a))
    y.val

variable (hP : p+1+1 = (P : ℤ)) (hr : Extended N D P ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, ∑ j, ‖f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖g c j‖ ≤ s)

set_option maxHeartbeats 600000 in
include hP hr hJ hK hf hg in
theorem extended_bounds (ht : Durations m t β (duration ε Jmin))
    (hu : Durations m u β (duration ε Jmin)) :
    Bounds (pairKernel h (by have := hr.range; omega) (TimeBlocks.balanced M m ht.blocks) N L)
      (Sum.elim (electricZ t u J f) (magneticZ h t u K g P))
      (Sum.elim siteSize siteSize) D L m := by
  have := hr.range
  refine suppression h _ (by omega) _ _ hr.small.1 hr.small.2 ?_ ?_
  · exact small_mass (primalGrid (ZMod N) D L) false (p := p) J _
      (fun _ => Function.bijective_id) hr (by omega) ht hu hJ
      (fun c => (slice_weights ht hr.source hr.slice_small (P-1) (f c) (hf c)).1)
  · let C := (matching (dual (ZMod N) D L) D (p+1+1) (q+1+1) (by omega)).symm
    let A := (matching (dual (ZMod N) D L) D (p+1+1+1) (q+1) (by omega)).symm
    exact small_mass (orientedGrid (ZMod N) D L) true (p := q) (fun a => K (A a))
      (fun c i => magnetic (Wperp (P-1) (u i) (g (C c))))
      (fun j => (gridCell (ZMod N) D L j).symm.bijective) hr (by omega) hu ht
      (fun a => hK (A a))
      (fun c => (slice_weights hu hr.source hr.slice_small (P-1) (g (C c)) (hg (C c))).2)

end
end PolymerGas.Activity
