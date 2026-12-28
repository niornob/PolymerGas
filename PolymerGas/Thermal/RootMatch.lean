import PolymerGas.Thermal.SiteMap
import PolymerGas.Thermal.KeepTransport

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {N : ℕ}
    {X : Cellular (ZMod N)} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}
variable {D L : ℕ} [NeZero L] (G : Grid X D L)

theorem ChainMatch.roots_card (h : ChainMatch C d r c z w) (hr : 2*r < b) :
    (roots G (equalBlocks B a) d z).card = (roots G (equalBlocks b a) d w).card := by
  let x := G.history (equalBlocks B a) d z
  have hx (i) (hi : x i ≠ 0) : Span r c (block i) := by
    obtain ⟨u,hu,rfl⟩ := (G.history_ne _ _ _ _).mp hi
    rw [← time_address]
    exact h.band u hu
  apply retained_transport C.siteMap
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := (G.history_ne _ _ _ _).mp hi
    exact (G.history_ne _ _ _ _).mpr ⟨_,h.occupied u hu,address_map C G d u⟩
  · intro j hj
    obtain ⟨v,hv,rfl⟩ := (G.history_ne _ _ _ _).mp hj
    obtain ⟨u,hu,rfl⟩ := h.onto v hv
    exact ⟨_,(G.history_ne _ _ _ _).mpr ⟨u,hu,rfl⟩,(address_map C G d u).symm⟩
  · exact fun i j hi hj => site_inj hr (hx i hi) (hx j hj)
  · intro i
    cases i <;> exact Iff.rfl
  · exact fun i j hi hj => site_covers C hr (hx i hi) (hx j hj)

end
end PolymerGas.Thermal
