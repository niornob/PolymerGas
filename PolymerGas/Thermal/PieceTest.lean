import PolymerGas.Thermal.Repair

namespace PolymerGas.Thermal
open Cubical Gas
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {X : Cellular (ZMod N)}
    (G : Grid X D L) {p : ℤ}

omit [NeZero L] in
/-- A connected nonzero label occurs precisely when its values and the
zeros on its external contact boundary match. This needs no cycle hypothesis. -/
theorem mem_pieces_iff (x : X.Col (p+1)) (z : G.Component p) :
    z ∈ pieces G x ↔ ∀ j k, z.val j ≠ 0 → (G.touch (p+1)).meet j k → x k = z.val k := by
  rw [pieces,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨i,_,h⟩ j k hj hjk
    rw [← h] at hj ⊢
    obtain ⟨hr,hj'⟩ := Contact.piece_ne.mp hj
    by_cases hk : x k = 0
    · simp [Contact.piece,hk]
    · exact (if_pos (hr.tail ⟨hj',hk,hjk⟩)).symm
  · intro hh
    obtain ⟨i,hi⟩ := Function.ne_iff.mp z.property.2.1
    have he (j) (hj : z.val j ≠ 0) := hh j j hj ((G.touch _).self j)
    refine ⟨i,by rw [he i hi]; exact hi,Contact.piece_unique z.property.2.2 hi he ?_⟩
    intro j k hj hk hjk
    rwa [← hh j k hj hjk]

/-- To compute a correction at b it suffices to read checks touching
some box of side 2t+2 containing b. -/
def readRegion (t : ℕ) (b : X.cell (p+1+1)) (i : X.cell (p+1)) : Prop :=
  ∃ B : Box D L, (∀ j, (B j).width = 2*t+2) ∧ G.region B (p+1+1) b ∧
    ∃ j, G.region B (p+1) j ∧ (G.touch (p+1)).meet j i

theorem repair_local (hp : 0 < p+1) (t : ℕ) (hL : 2*t+2 < L)
    (x y : X.Col (p+1)) (b : X.cell (p+1+1))
    (he : ∀ i, readRegion G t b i → x i = y i) :
    repair G hp t hL x b = repair G hp t hL y b := by
  rw [repair,repair,Finset.sum_apply,Finset.sum_apply]
  have aux (w : X.Col (p+1)) :
      (∑ z ∈ pieces G w, G.correction hp t hL z b) =
      ∑ z : G.Component p, if z ∈ pieces G w then G.correction hp t hL z b else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [aux,aux]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hn : G.correction hp t hL z b = 0
  · simp [hn]
  have hs : (sites z.val).card ≤ t := by
    by_contra! hh
    exact hn (by rw [G.correction_large hp t hL z hh]; rfl)
  obtain ⟨B,hw,hz,hf,_⟩ := G.correction_small hp t hL z hs
  have ht (j i) (hj : z.val j ≠ 0) (hi : (G.touch (p+1)).meet j i) :
      x i = y i := he i ⟨B,hw,hf b hn,j,hz j hj,hi⟩
  have hm : z ∈ pieces G x ↔ z ∈ pieces G y := by
    rw [mem_pieces_iff,mem_pieces_iff]
    exact ⟨fun h j i hj hi => (ht j i hj hi).symm.trans (h j i hj hi),
      fun h j i hj hi => (ht j i hj hi).trans (h j i hj hi)⟩
  simp only [hm]

end
end PolymerGas.Thermal
