import PolymerGas.Gas.Components
import PolymerGas.Cubical.ShortPath

/-! A measurement reads cells of the assembled family. A single polymer can
give several measured components, but two distinct polymers cannot give one. -/

namespace PolymerGas.Thermal
open Cubical Gas
open scoped Classical
noncomputable section

variable {I J K R : Type} [Fintype I] (G : Contact I) (r : ℕ)

def HasComponent [Zero R] (x : I → R) : Prop :=
  ∃ i, x i ≠ 0 ∧ r ≤ (sites (G.piece x i)).card

theorem component_size [Zero R] {x : I → R} (h : HasComponent G r x) :
    r ≤ (sites x).card := by
  obtain ⟨i, _, hi⟩ := h
  exact hi.trans (Finset.card_le_card fun j hj =>
    (mem_sites j).mpr (Contact.piece_ne.mp ((mem_sites j).mp hj)).2)

theorem component_congr [Zero R] {x y : I → R} (h : ∀ i, x i ≠ 0 ↔ y i ≠ 0) :
    HasComponent G r x ↔ HasComponent G r y := by
  have he (i) : sites (G.piece x i) = sites (G.piece y i) := by
    ext j
    simp only [mem_sites, Contact.piece_ne]
    exact and_congr ⟨fun p => Contact.reach_mono p (fun k => (h k).mp),
      fun p => Contact.reach_mono p (fun k => (h k).mpr)⟩ (h j)
  simp only [HasComponent, he, h]

variable [Fintype J] [CommRing R] {H : Contact J} {A : Matrix K J R}
    (ρ : I → J) (lift : ∀ i j, G.meet i j → H.meet (ρ i) (ρ j))
    (s : H.Family A)

omit [Fintype I] in
include lift in
theorem piece_on_cut {a : H.Polymer A} (ha : a ∈ s.val) {i : I} (hi : a.val (ρ i) ≠ 0) :
    G.piece ((Contact.assemble s).val ∘ ρ) i = G.piece (a.val ∘ ρ) i := by
  apply Contact.piece_unique (G.piece_connected _ _) (by rwa [G.piece_self])
  · intro j hj
    obtain ⟨hij, hj'⟩ := Contact.piece_ne.mp hj
    rw [Contact.piece_eq hij, G.piece_self]
    exact Contact.assemble_agree s a ha _ hj'
  · intro j k hj hk hmeet
    obtain ⟨hij, hj'⟩ := Contact.piece_ne.mp hj
    obtain ⟨b, hb, hbk⟩ := Contact.covered s (ρ k) hk
    have hab : a = b := by
      by_contra hn
      exact s.property a ha b hb hn _ _ hj' hbk (lift _ _ hmeet)
    subst b
    exact Contact.piece_ne.mpr ⟨hij.tail ⟨hj', hbk, hmeet⟩, hbk⟩

include lift in
theorem component_assemble :
    HasComponent G r ((Contact.assemble s).val ∘ ρ) ↔
      ∃ a ∈ s.val, HasComponent G r (a.val ∘ ρ) := by
  constructor
  · rintro ⟨i, hi, hsize⟩
    obtain ⟨a, ha, hai⟩ := Contact.covered s (ρ i) hi
    rw [piece_on_cut G ρ lift s ha hai] at hsize
    exact ⟨a, ha, i, hai, hsize⟩
  · rintro ⟨a, ha, i, hi, hsize⟩
    refine ⟨i, ?_, ?_⟩
    · exact (Contact.assemble_agree s a ha _ hi).trans_ne hi
    · rwa [piece_on_cut G ρ lift s ha hi]

end
end PolymerGas.Thermal
