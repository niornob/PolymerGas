import PolymerGas.Thermal.MatchBand
import PolymerGas.Thermal.SiteMap
import PolymerGas.Thermal.ContactTransport

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}
variable {D L : ℕ} (G : Grid X D L)

theorem fine_meet (C : TimeCover b B a) (hr : 2*r+1 < b)
    {i j : Spacetime.Cell X p (B*a)}
    (hi : Span r c (timeBlock (equalBlocks B a) d i))
    (hj : Span r c (timeBlock (equalBlocks B a) d j)) :
    (G.fineContact (equalBlocks B a) d p).meet i j ↔
      (G.fineContact (equalBlocks b a) d p).meet (C.cellMap i) (C.cellMap j) := by
  rw [time_address G] at hi hj
  simp only [Grid.fineContact,address_map,site_meet C hr hi hj]

theorem ChainMatch.connected (h : ChainMatch C d r c z w) (hr : 2*r+1 < b) :
    (G.fineContact (equalBlocks B a) d p).Connected z ↔
      (G.fineContact (equalBlocks b a) d p).Connected w :=
  connected_transport C.cellMap h.occupied h.onto (h.injective (by omega))
    (fun i j hi hj => fine_meet G C hr (h.band i hi) (h.band j hj))

theorem ChainMatch.apart {z' : Spacetime.Col X p (B*a)} {w' : Spacetime.Col X p (b*a)}
    (h : ChainMatch C d r c z w) (h' : ChainMatch C d r c z' w') (hr : 2*r+1 < b) :
    (G.fineContact (equalBlocks B a) d p).Apart z z' ↔
      (G.fineContact (equalBlocks b a) d p).Apart w w' := by
  constructor
  · intro hh i j hi hj
    obtain ⟨u,hu,rfl⟩ := h.onto i hi
    obtain ⟨v,hv,rfl⟩ := h'.onto j hj
    exact mt (fine_meet G C hr (h.band u hu) (h'.band v hv)).mpr (hh u v hu hv)
  · intro hh i j hi hj
    exact mt (fine_meet G C hr (h.band i hi) (h'.band j hj)).mp
      (hh _ _ (h.occupied i hi) (h'.occupied j hj))

end
end PolymerGas.Thermal
