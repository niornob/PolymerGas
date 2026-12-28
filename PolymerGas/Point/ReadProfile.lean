import PolymerGas.Point.Profile

/-! Removing the powers of the marked edges preserves the occupied graph and the counts v, k, f. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] {r : TorusSite D L}

abbrev TorusField (N D L : ℕ) [NeZero L] := Field (torus (ZMod N) D L)

def profileOf (x : TorusField N D L) : Profile N D L :=
  ⟨labels (torus (ZMod N) D L) x, edgesOf (torus (ZMod N) D L) x, flux (torus (ZMod N) D L) x⟩

structure RootedField (r : TorusSite D L) (v k f : ℕ) (x : TorusField N D L) : Prop where
  legal : Legal (torus (ZMod N) D L) x
  connected : (spatialGraph D L).Connected x
  here : x r ≠ 0
  vertices : (occupied (profileOf x).vertex).card = v
  edges : (profileOf x).links.card = k
  faces : (occupied (profileOf x).tile).card = f

theorem mark_ne_label {m : Mark N} (h : m.1 = 0 ∧ m.2.2 = 0) : m.2.1 ≠ 0 ↔ m ≠ 0 := by
  refine not_congr ⟨fun he => Prod.ext h.1 (Prod.ext he h.2),?_⟩
  rintro rfl
  rfl

theorem profile_live {x : TorusField N D L} (h : Legal (torus (ZMod N) D L) x)
    (i : TorusSite D L) : live (profileOf x) i ↔ x i ≠ 0 := by
  rcases i with a | b | c
  · exact mark_ne_label (m := x (.inl a)) (h.shape (.inl a))
  · change b ∈ edgesOf _ x ↔ _
    simp [edgesOf]
  · exact mark_ne_label (m := x (.inr (.inr c))) (h.shape (.inr (.inr c)))

theorem read_root {x : TorusField N D L} (h : RootedField r v k f x) :
    RootProfile r v k f (profileOf x) := by
  refine ⟨h.vertices,h.edges,h.faces,?_,inactive_equal x h.legal⟩
  have he : footprint (profileOf x) = Finset.univ.filter (fun i : TorusSite D L => x i ≠ 0) := by
    ext i
    simp [mem_footprint,profile_live h.legal]
  rw [he]
  exact (spatialGraph D L).rooted_support r x h.connected h.here

end
end PolymerGas.Point
