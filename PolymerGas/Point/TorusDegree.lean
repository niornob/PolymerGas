import PolymerGas.Point.SpatialDegree
import PolymerGas.Point.LiftContact
import PolymerGas.Point.LiftCard

/-! The torus never has more distinct neighbors than the infinite lattice, even at period one. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D : ℕ}

theorem finite_neighbors {i : TorusSite D 0} (s : Finset (TorusSite D 0))
    (h : ∀ j ∈ s, (spatialGraph D 0).meet i j ∧ j ≠ i) :
    s.card ≤ latticeDegree i := by
  letI := neighborType i
  let f : ↥s → (spatialGraph D 0).Neighbor i := fun j => ⟨j.val,h _ j.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : (spatialGraph D 0).Neighbor i => z.val) he)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem degree_at_lift (L : ℕ) [NeZero L] (i : TorusSite D 0) :
    Fintype.card ((spatialGraph D L).Neighbor (reduceSite L i)) ≤ latticeDegree i := by
  let s := Finset.univ.filter fun j =>
    (spatialGraph D L).meet (reduceSite L i) j ∧ j ≠ reduceSite L i
  have hs : Fintype.card ((spatialGraph D L).Neighbor (reduceSite L i)) = s.card := by
    simp [Contact.Neighbor,Fintype.card_subtype,s]
  rw [hs]
  obtain ⟨t,ht,hn⟩ := lift_card (reduceSite L)
    (fun z => (spatialGraph D 0).meet i z ∧ z ≠ i) s (by
      intro j hj
      obtain ⟨h,hne⟩ := (Finset.mem_filter.mp hj).2
      exact lift_neighbor h hne)
  exact ht ▸ finite_neighbors t hn

theorem torus_degree (D L : ℕ) [NeZero L] :
    (spatialGraph D L).DegreeLE (spatialDegree D) := by
  intro j
  obtain ⟨i,rfl⟩ := reduce_site_onto j
  exact (degree_at_lift L i).trans (degree_le i)

end
end PolymerGas.Point
