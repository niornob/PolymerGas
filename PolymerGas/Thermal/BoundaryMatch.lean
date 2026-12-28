import PolymerGas.Thermal.MatchBand
import PolymerGas.Thermal.SlabBand

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X (p+1) (B*a)} {w : Spacetime.Col X (p+1) (b*a)}

namespace ChainMatch

theorem boundary_agree (h : ChainMatch C d r c z w) (hr : 2*(r+1) < b)
    (i : Spacetime.Cell X p (B*a)) (hi : Span (r+1) c (timeBlock (equalBlocks B a) d i)) :
    (product X (b*a)).boundary p w (C.cellMap i) =
      (product X (B*a)).boundary p z i := by
  have hv (j : ZMod (B*a))
      (hj : Span (r+1+1) c ((equalBlocks B a).owner (slabIndex d j))) :
      vert X (p+1) w (C.fine j) = vert X (p+1) z j := by
    funext x
    exact h.agree (s := r+1+1) (i := .inr (j,x)) (by omega) hj
  rcases i with ⟨j,x⟩|⟨j,x⟩
  · change Span (r+1) c ((equalBlocks B a).owner j) at hi
    have hu : hor X (p+1) w (C.fine j) = hor X (p+1) z j := by
      funext v
      exact h.agree (s := r+1) (i := .inl (j,v)) (by omega) hi
    change hor X p ((product X (b*a)).boundary p w) (C.fine j) x =
      hor X p ((product X (B*a)).boundary p z) j x
    have he : C.fine j - 1 = C.fine (j-1) := by simp
    obtain ⟨ha,hb⟩ := slab_span (equalBlocks B a) d j
    rw [boundary_hor,boundary_hor,hu,he,hv _ (hi.trans hb),hv _ (hi.trans ha)]
  · change vert X p ((product X (b*a)).boundary p w) (C.fine j) x =
      vert X p ((product X (B*a)).boundary p z) j x
    rw [boundary_vert,boundary_vert,hv j (hi.mono (by omega))]

theorem boundary (h : ChainMatch C d r c z w) (hr : 2*(r+1) < b) :
    ChainMatch C d (r+1) c ((product X (B*a)).boundary p z)
      ((product X (b*a)).boundary p w) := by
  have hu := boundary_band _ _ h.band
  refine ⟨hu,fun i hi => h.boundary_agree hr i (hu i hi),?_⟩
  intro j hj
  obtain ⟨i,⟨he,hs⟩,_⟩ := cell_lift C hr (boundary_band _ _ h.below j hj)
  refine ⟨i,?_,he⟩
  rwa [← h.boundary_agree hr i hs,he]

theorem closed (h : ChainMatch C d r c z w) (hr : 2*(r+1) < b) :
    (product X (B*a)).boundary p z = 0 ↔ (product X (b*a)).boundary p w = 0 :=
  not_iff_not.mp (h.boundary hr).nonzero

end ChainMatch

end
end PolymerGas.Thermal
