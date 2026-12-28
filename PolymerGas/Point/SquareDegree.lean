import PolymerGas.Point.SquareGraph
import PolymerGas.Point.SpatialDegree

/-! The maximum over distinct square lattice neighbors exists and is attained. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

theorem square_coord {i k : TorusSite 2 0} (h : (squareGraph 0).meet i k) (j : Fin 2) :
    coord (siteCube i) j - 2 ≤ coord (siteCube k) j ∧
    coord (siteCube k) j ≤ coord (siteCube i) j + 2 := by
  rcases h with h | ⟨c,d,b,rfl,rfl,hc,hd⟩
  · exact neighbor_coord h j
  · simp only [siteCube]
    have := face_coord hc j
    have := face_coord hd j
    omega

theorem square_neighbor_injective (i : TorusSite 2 0) :
    Function.Injective (fun j : (squareGraph 0).Neighbor i => neighborCode i j.val) := by
  intro j k he
  obtain ⟨ht,hs,hc⟩ := (show siteKind j.val = siteKind k.val ∧
      (siteCube j.val).2 = (siteCube k.val).2 ∧
      (neighborCode i j.val).2.2 = (neighborCode i k.val).2.2 from
    ⟨congrArg Prod.fst he,congrArg (fun z => z.2.1) he,congrArg (fun z => z.2.2) he⟩)
  apply Subtype.ext
  apply site_determined ht
  refine Prod.ext (funext fun r => ?_) hs
  exact offset_injective (square_coord j.property.1 r) (square_coord k.property.1 r)
    (congrFun hc r)

def squareNeighborType (i : TorusSite 2 0) : Fintype ((squareGraph 0).Neighbor i) :=
  Fintype.ofInjective _ (square_neighbor_injective i)

def squareLatticeDegree (i : TorusSite 2 0) : ℕ :=
  @Fintype.card _ (squareNeighborType i)

theorem square_lattice_bound (i : TorusSite 2 0) : squareLatticeDegree i ≤ Fintype.card (NeighborCode 2) := by
  letI := squareNeighborType i
  exact Fintype.card_le_of_injective _ (square_neighbor_injective i)

theorem square_degree_maximum :
    ∃ m, (∃ i : TorusSite 2 0, squareLatticeDegree i = m) ∧ ∀ i : TorusSite 2 0, squareLatticeDegree i ≤ m := by
  let P := fun n => ∃ i : TorusSite 2 0, n ≤ squareLatticeDegree i
  have h0 : P 0 := ⟨.inl (origin 2 0),Nat.zero_le _⟩
  have hb : ∀ n, P n → n ≤ Fintype.card (NeighborCode 2) := by
    rintro n ⟨i,hi⟩
    exact hi.trans (square_lattice_bound i)
  obtain ⟨m,⟨i,hi⟩,hm⟩ := bounded_maximum P h0 _ hb
  have hall (j : TorusSite 2 0) : squareLatticeDegree j ≤ m := hm _ ⟨j,le_rfl⟩
  exact ⟨m,⟨i,le_antisymm (hall i) hi⟩,hall⟩

def squareDegree : ℕ := square_degree_maximum.choose

theorem square_degree_attained : ∃ i : TorusSite 2 0, squareLatticeDegree i = squareDegree :=
  square_degree_maximum.choose_spec.1

theorem square_degree_le (i : TorusSite 2 0) : squareLatticeDegree i ≤ squareDegree :=
  square_degree_maximum.choose_spec.2 i

theorem square_degree_pos : 0 < squareDegree := by
  let a : TorusSite 2 0 := .inl (origin 2 0)
  let b : Link 2 0 := ⟨(0,{0}),by simp⟩
  have hb : IsFace (origin 2 0).val b.val := ⟨Finset.empty_subset _,fun _ => .inl rfl⟩
  let j : (squareGraph 0).Neighbor a :=
    ⟨.inr (.inl b),.inl ⟨.inl a,rfl,hb⟩,by simp [a]⟩
  letI := squareNeighborType a
  exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨j⟩) (square_degree_le a)

end
end PolymerGas.Point
