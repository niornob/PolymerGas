import PolymerGas.Cubical.Corrected

/-! Fill all connected pieces separately. Every nonzero coefficient in the sum witnesses a box containing a site of the original cycle. -/

namespace PolymerGas.Point
open Gas.Contact Cubical
open scoped Classical
noncomputable section

variable {N D L t : ℕ} [NeZero N] [NeZero L] {X : Cellular (ZMod N)}
    (G : Grid X D L) {p : ℤ}

omit [NeZero N] [NeZero L] in
theorem part_subset (x : Cycle (X.bd p)) {z : G.Component p}
    (hz : z ∈ (decompose (G.rows p) x).val) : sites z.val ⊆ sites x.val := by
  obtain ⟨i,hi,he⟩ := (mem_decompose _ _ _).mp hz
  rw [← he]
  intro j hj
  exact (mem_sites j).mpr (piece_ne.mp ((mem_sites j).mp hj)).2

def WithinBoxes (t : ℕ) (x : X.Col (p+1)) (y : X.Col (p+1+1)) : Prop :=
  ∀ j, y j ≠ 0 → ∃ i, x i ≠ 0 ∧ ∃ B : Box D L, (∀ r, (B r).width = 2*t+2) ∧
    G.region B (p+1) i ∧ G.region B (p+1+1) j

theorem fill_pieces (hp : 0 < p+1) (hL : 2*t+2 < L) (x : X.Col (p+1))
    (hx : X.boundary p x = 0) (hn : (sites x).card ≤ t) :
    ∃ y : X.Col (p+1+1), X.boundary (p+1) y = x ∧ WithinBoxes G t x y := by
  let c : Cycle (X.bd p) := ⟨x,hx⟩
  have hs : ∀ z ∈ (decompose (G.rows p) c).val, (sites z.val).card ≤ t :=
    fun z hz => (Finset.card_le_card (part_subset G c hz)).trans hn
  refine ⟨G.totalCorrection hp t hL c,G.correct_all hp t hL c hs,?_⟩
  intro j hj
  rw [Grid.totalCorrection,Finset.sum_apply] at hj
  obtain ⟨z,hz,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨B,hB,hu,hv,_⟩ := G.correction_small hp t hL z (hs z hz)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp z.property.2.1
  have hi' : x i ≠ 0 := (mem_sites i).mp (part_subset G c hz ((mem_sites i).mpr hi))
  exact ⟨i,hi',B,hB,hu i hi,hv j hj⟩

end
end PolymerGas.Point
