import PolymerGas.Gas.Contact
import PolymerGas.Gas.Row

/-! A cycle is equivalent to an unordered compatible family of nonzero connected cycles. -/

namespace PolymerGas.Gas.Contact
open Matrix
open scoped Classical
noncomputable section

variable {I J R : Type} [Fintype I] [CommRing R] (G : Contact I) (A : Matrix J I R)

/-- Cells contributing to a common boundary equation have intersecting closures. -/
def LocalRows := ∀ j i k, A j i ≠ 0 → A j k ≠ 0 → G.meet i k

abbrev Cycle := LinearMap.ker A.mulVecLin

abbrev Polymer := {x : I → R // A.mulVecLin x = 0 ∧ x ≠ 0 ∧ G.Connected x}

abbrev Family := {s : Finset (G.Polymer A) //
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Apart a.val b.val}

variable {G A}

theorem piece_cycle (loc : G.LocalRows A) (x : Cycle A) (i : I) :
    A.mulVecLin (G.piece x.val i) = 0 := by
  funext j
  exact restrict_row (A j) x.val (G.Reach x.val i) (congrFun (LinearMap.mem_ker.mp x.property) j)
    (fun k l hk hl hx hy h => h.tail ⟨hx, hy, loc j k l hk hl⟩)

def component (loc : G.LocalRows A) (x : Cycle A) (i : {i // x.val i ≠ 0}) :
    G.Polymer A :=
  ⟨G.piece x.val i.val, piece_cycle loc x i.val, fun hz =>
    i.property ((G.piece_self _ _).symm.trans (congrFun hz i.val)), G.piece_connected _ _⟩

/-- Duplicate roots of a component give one member of the finset. -/
def decompose (loc : G.LocalRows A) (x : Cycle A) : G.Family A := by
  refine ⟨Finset.univ.image (component loc x), ?_⟩
  intro a ha b hb hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact pieces_apart (G := G) (x := x.val) (i := i.val) (j := j.val)
    (fun h => hn (Subtype.ext h))

def assemble (s : G.Family A) : Cycle A :=
  ⟨∑ a ∈ s.val, a.val, by
    rw [LinearMap.mem_ker, map_sum]
    exact Finset.sum_eq_zero fun a _ => a.property.1⟩

theorem mem_decompose (loc : G.LocalRows A) (x : Cycle A) (a : G.Polymer A) :
    a ∈ (decompose loc x).val ↔ ∃ i, x.val i ≠ 0 ∧ G.piece x.val i = a.val := by
  change a ∈ Finset.univ.image (component loc x) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext he⟩

theorem assemble_apply (s : G.Family A) (i : I) :
    (assemble s).val i = ∑ a ∈ s.val, a.val i := by
  exact Finset.sum_apply _ _ _

theorem unique_at (s : G.Family A) (i : I) (a : G.Polymer A) (ha : a ∈ s.val)
    (b : G.Polymer A) (hb : b ∈ s.val) (hai : a.val i ≠ 0) (hbi : b.val i ≠ 0) :
    a = b := by
  by_contra h
  exact s.property a ha b hb h i i hai hbi (G.self i)

theorem assemble_agree (s : G.Family A) (a : G.Polymer A) (ha : a ∈ s.val)
    (i : I) (hi : a.val i ≠ 0) : (assemble s).val i = a.val i := by
  rw [assemble_apply]
  apply Finset.sum_eq_single_of_mem a ha
  intro b hb hba
  by_contra h
  exact hba (unique_at s i b hb a ha h hi)

theorem covered (s : G.Family A) (i : I) (hi : (assemble s).val i ≠ 0) :
    ∃ a ∈ s.val, a.val i ≠ 0 := by
  by_contra! h
  exact hi ((assemble_apply s i).trans (Finset.sum_eq_zero h))

theorem piece_assemble (s : G.Family A) (a : G.Polymer A) (ha : a ∈ s.val)
    (i : I) (hi : a.val i ≠ 0) : G.piece (assemble s).val i = a.val := by
  apply piece_unique a.property.2.2 hi (assemble_agree s a ha)
  intro j k hj hk hmeet
  obtain ⟨b, hb, hbk⟩ := covered s k hk
  by_cases hab : a = b
  · rwa [hab]
  · exact (s.property a ha b hb hab j k hj hbk hmeet).elim

theorem assemble_decompose (loc : G.LocalRows A) (x : Cycle A) :
    assemble (decompose loc x) = x := by
  apply Subtype.ext
  funext i
  by_cases hi : x.val i = 0
  · rw [hi, assemble_apply]
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨j, _, hj⟩ := (mem_decompose loc x a).mp ha
    rw [← hj]
    simp [piece, hi]
  · let a := component loc x ⟨i, hi⟩
    have ha : a ∈ (decompose loc x).val := (mem_decompose loc x a).mpr ⟨i, hi, rfl⟩
    have he : a.val i = x.val i := G.piece_self _ _
    exact (assemble_agree _ a ha i (he ▸ hi)).trans he

theorem decompose_assemble (loc : G.LocalRows A) (s : G.Family A) :
    decompose loc (assemble s) = s := by
  apply Subtype.ext
  ext a
  rw [mem_decompose]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨b, hb, hbi⟩ := covered s i hi
    have hba : b = a := Subtype.ext ((piece_assemble s b hb i hbi).symm.trans he)
    rwa [← hba]
  · intro ha
    obtain ⟨i, hi⟩ := Function.ne_iff.mp a.property.2.1
    exact ⟨i, by rw [assemble_agree s a ha i hi]; exact hi, piece_assemble s a ha i hi⟩

def components (loc : G.LocalRows A) : Cycle A ≃ G.Family A where
  toFun := decompose loc
  invFun := assemble
  left_inv := assemble_decompose loc
  right_inv := decompose_assemble loc

end
end PolymerGas.Gas.Contact
