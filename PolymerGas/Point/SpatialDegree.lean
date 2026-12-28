import PolymerGas.Point.NeighborCode
import PolymerGas.Point.Maximum
import PolymerGas.Point.Uniform

/-! The actual maximum degree of the infinite cubic lattice, excluding reflexive contact. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D : ℕ}

theorem degree_maximum (D : ℕ) :
    ∃ m, (∃ i : TorusSite D 0, latticeDegree i = m) ∧ ∀ i : TorusSite D 0, latticeDegree i ≤ m := by
  let P := fun n => ∃ i : TorusSite D 0, n ≤ latticeDegree i
  have h0 : P 0 := ⟨.inl (origin D 0),Nat.zero_le _⟩
  have hb : ∀ n, P n → n ≤ Fintype.card (NeighborCode D) := by
    rintro n ⟨i,hi⟩
    exact hi.trans (lattice_bound i)
  obtain ⟨m,⟨i,hi⟩,hm⟩ := bounded_maximum P h0 _ hb
  have hall (j : TorusSite D 0) : latticeDegree j ≤ m := hm _ ⟨j,le_rfl⟩
  exact ⟨m,⟨i,le_antisymm (hall i) hi⟩,hall⟩

def spatialDegree (D : ℕ) : ℕ := (degree_maximum D).choose

theorem degree_attained (D : ℕ) : ∃ i : TorusSite D 0, latticeDegree i = spatialDegree D :=
  (degree_maximum D).choose_spec.1

theorem degree_le (i : TorusSite D 0) : latticeDegree i ≤ spatialDegree D :=
  (degree_maximum D).choose_spec.2 i

theorem spatial_degree_pos (hd : 0 < D) : 0 < spatialDegree D := by
  let a : TorusSite D 0 := .inl (origin D 0)
  let b : Link D 0 := ⟨(0,{⟨0,hd⟩}),by simp⟩
  have hb : IsFace (origin D 0).val b.val := ⟨Finset.empty_subset _,fun _ => .inl rfl⟩
  let j : (spatialGraph D 0).Neighbor a :=
    ⟨.inr (.inl b),⟨.inl a,rfl,hb⟩,by simp [a]⟩
  letI := neighborType a
  exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨j⟩) (degree_le a)

end
end PolymerGas.Point
