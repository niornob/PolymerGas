import PolymerGas.Point.LatticeDistance

/-! A finite description of any neighbor relative to an integer root. Its cardinality is used only to prove that a maximum exists. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ}

def siteKind : TorusSite D L → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem site_determined {i j : TorusSite D L} (ht : siteKind i = siteKind j)
    (hc : siteCube i = siteCube j) : i = j := by
  rcases i with a | b | c <;> rcases j with x | y | z <;>
    simp only [siteKind] at ht <;> try contradiction
  · exact congrArg Sum.inl (Subtype.ext hc)
  · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext hc))
  · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext hc))

abbrev NeighborCode (D : ℕ) := Fin 3 × Finset (Fin D) × (Fin D → Fin 5)

def neighborCode (i j : TorusSite D 0) : NeighborCode D :=
  (siteKind j, (siteCube j).2, fun r => offset (coord (siteCube i) r) (coord (siteCube j) r))

theorem neighbor_injective (i : TorusSite D 0) :
    Function.Injective (fun j : (spatialGraph D 0).Neighbor i => neighborCode i j.val) := by
  intro j k he
  obtain ⟨ht,hs,hc⟩ := (show siteKind j.val = siteKind k.val ∧
      (siteCube j.val).2 = (siteCube k.val).2 ∧
      (neighborCode i j.val).2.2 = (neighborCode i k.val).2.2 from
    ⟨congrArg Prod.fst he,congrArg (fun z => z.2.1) he,congrArg (fun z => z.2.2) he⟩)
  apply Subtype.ext
  apply site_determined ht
  refine Prod.ext (funext fun r => ?_) hs
  exact offset_injective (neighbor_coord j.property.1 r) (neighbor_coord k.property.1 r)
    (congrFun hc r)

def neighborType (i : TorusSite D 0) : Fintype ((spatialGraph D 0).Neighbor i) :=
  Fintype.ofInjective _ (neighbor_injective i)

def latticeDegree (i : TorusSite D 0) : ℕ :=
  @Fintype.card _ (neighborType i)

theorem lattice_bound (i : TorusSite D 0) : latticeDegree i ≤ Fintype.card (NeighborCode D) := by
  letI := neighborType i
  exact Fintype.card_le_of_injective _ (neighbor_injective i)

end
end PolymerGas.Point
