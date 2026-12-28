import PolymerGas.Point.Adjacency
import PolymerGas.Gas.Rooted

/-! A profile retains the support and vertex and face labels. The aggregate edge powers have already been summed. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ}

abbrev Vtx (D L : ℕ) := Cell D L (0:ℤ)
abbrev Link (D L : ℕ) := Cell D L ((0:ℤ)+1)
abbrev Tile (D L : ℕ) := Cell D L ((0:ℤ)+1+1)

structure Profile (N D L : ℕ) where
  vertex : Vtx D L → ZMod N
  links : Finset (Link D L)
  tile : Tile D L → ZMod N

def live (z : Profile N D L) : TorusSite D L → Prop
  | .inl a => z.vertex a ≠ 0
  | .inr (.inl b) => b ∈ z.links
  | .inr (.inr c) => z.tile c ≠ 0

def footprint [NeZero L] (z : Profile N D L) := Finset.univ.filter (live z)

def rootValue (z : Profile N D L) : TorusSite D L → ZMod N
  | .inl a => z.vertex a
  | _ => 0

structure RootProfile [NeZero L] (r : TorusSite D L) (v k f : ℕ) (z : Profile N D L) : Prop where
  vertices : (occupied z.vertex).card = v
  edges : z.links.card = k
  faces : (occupied z.tile).card = f
  rooted : (spatialGraph D L).Rooted r (footprint z)
  propagate : ∀ b : Link D L, b ∉ z.links → ∀ a w : Vtx D L,
    IsFace a.val b.val → IsFace w.val b.val → z.vertex a = z.vertex w

def axis (b : Link D L) : Fin D :=
  (Finset.card_eq_one.mp (show b.val.2.card = 1 by have := b.property; omega)).choose

theorem axis_spec (b : Link D L) : b.val.2 = {axis b} :=
  (Finset.card_eq_one.mp (show b.val.2.card = 1 by have := b.property; omega)).choose_spec

def tip (b : Link D L) (t : ZMod L) : Vtx D L :=
  ⟨face b.val (axis b) t,face_degree b _ (by rw [axis_spec]; simp) t⟩

theorem tip_cases (a : Vtx D L) (b : Link D L) (h : IsFace a.val b.val) :
    a = tip b 0 ∨ a = tip b 1 := by
  obtain ⟨j,t,ht⟩ := facet_form a b h
  have hj : j.val = axis b := by simpa [axis_spec b] using j.property
  rw [hj] at ht
  cases t
  · exact .inl (Subtype.ext ht)
  · exact .inr (Subtype.ext ht)

def linkAnswer (z : Profile N D L) (b : Link D L) : Option (ZMod N × ZMod N) :=
  if b ∈ z.links then some (z.vertex (tip b 0),z.vertex (tip b 1)) else none

def tileAnswer (z : Profile N D L) (c : Tile D L) : Option (ZMod N) :=
  if z.tile c ≠ 0 then some (z.tile c) else none

theorem mem_footprint [NeZero L] (z : Profile N D L) (i : TorusSite D L) :
    i ∈ footprint z ↔ live z i := by simp [footprint]

end
end PolymerGas.Point
