import PolymerGas.Thermal.ShortPieces
import PolymerGas.Cubical.SpatialLocal

namespace PolymerGas.Thermal
open Cubical Gas
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {X : Cellular (ZMod N)}
    (G : Grid X D L) {p : ℤ}

/-- This test uses a single labelled piece. It is defined even on labels
outside the joint spectrum. -/
def pieces (x : X.Col (p+1)) : Finset (G.Component p) :=
  Finset.univ.filter fun z => ∃ i, x i ≠ 0 ∧ (G.touch (p+1)).piece x i = z.val

omit [NeZero L] in
theorem pieces_cycle (x : X.Col (p+1)) (hx : X.boundary p x = 0) :
    pieces G x = (Contact.decompose (G.rows p) ⟨x,hx⟩).val := by
  ext a
  rw [pieces,Finset.mem_filter,Contact.mem_decompose]
  exact and_iff_right (Finset.mem_univ a)

/-- Count each labelled component once. The fixed local filling vanishes
on all pieces larger than the cutoff. -/
def repair (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (x : X.Col (p+1)) :=
  ∑ z ∈ pieces G x, G.correction hp t hL z

theorem repair_boundary (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L) (x : X.Col (p+1))
    (hx : X.boundary p x = 0) (hs : ¬ HasComponent (G.touch (p+1)) (t+1) x) :
    X.boundary (p+1) (repair G hp t hL x) = x := by
  rw [repair,pieces_cycle G x hx,map_sum]
  let y : Contact.Cycle (X.bd p) := ⟨x,hx⟩
  refine Eq.trans ?_ (congrArg Subtype.val (Contact.assemble_decompose (G.rows p) y))
  apply Finset.sum_congr rfl
  intro z hz
  have hn := short_decomposition (G.rows p) y hs z hz
  obtain ⟨_,_,_,_,he⟩ := G.correction_small hp t hL z hn
  exact he

end
end PolymerGas.Thermal
