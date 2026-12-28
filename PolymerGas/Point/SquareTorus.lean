import PolymerGas.Point.SquareDegree
import PolymerGas.Point.LiftContact
import PolymerGas.Point.LiftCard

/-! Lift the common edge before lifting the second tile. Coincident periodic images cost only one neighbor. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

theorem lift_square_neighbor {L : ℕ} {i : TorusSite 2 0} {j : TorusSite 2 L}
    (h : (squareGraph L).meet (reduceSite L i) j) (hne : j ≠ reduceSite L i) :
    ∃ z, ((squareGraph 0).meet i z ∧ z ≠ i) ∧ reduceSite L z = j := by
  rcases h with h | ⟨c,d,b,hi,rfl,hc,hd⟩
  · obtain ⟨z,⟨hm,hn⟩,he⟩ := lift_neighbor h hne
    exact ⟨z,⟨.inl hm,hn⟩,he⟩
  · rcases i with a | e | w <;> simp only [reduceSite] at hi
    · cases hi
    · cases hi
    · obtain rfl := (Sum.inr.inj (Sum.inr.inj hi)).symm
      obtain ⟨u,hu,rfl⟩ := lower_cell hc
      obtain ⟨v,hv,rfl⟩ := upper_cell hd
      exact ⟨.inr (.inr v),⟨.inr ⟨w,v,u,rfl,rfl,hu,hv⟩,
        fun e => hne (congrArg (reduceSite L) e)⟩,rfl⟩

theorem square_finite_neighbors {i : TorusSite 2 0} (s : Finset (TorusSite 2 0))
    (h : ∀ j ∈ s, (squareGraph 0).meet i j ∧ j ≠ i) :
    s.card ≤ squareLatticeDegree i := by
  letI := squareNeighborType i
  let f : ↥s → (squareGraph 0).Neighbor i := fun j => ⟨j.val,h _ j.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : (squareGraph 0).Neighbor i => z.val) he)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem square_degree_at_lift (L : ℕ) [NeZero L] (i : TorusSite 2 0) :
    Fintype.card ((squareGraph L).Neighbor (reduceSite L i)) ≤ squareLatticeDegree i := by
  let s := Finset.univ.filter fun j =>
    (squareGraph L).meet (reduceSite L i) j ∧ j ≠ reduceSite L i
  have hs : Fintype.card ((squareGraph L).Neighbor (reduceSite L i)) = s.card := by
    simp [Contact.Neighbor,Fintype.card_subtype,s]
  rw [hs]
  obtain ⟨t,ht,hn⟩ := lift_card (reduceSite L)
    (fun z => (squareGraph 0).meet i z ∧ z ≠ i) s (by
      intro j hj
      obtain ⟨h,hne⟩ := (Finset.mem_filter.mp hj).2
      exact lift_square_neighbor h hne)
  exact ht ▸ square_finite_neighbors t hn

theorem square_torus_degree (L : ℕ) [NeZero L] :
    (squareGraph L).DegreeLE (squareDegree) := by
  intro j
  obtain ⟨i,rfl⟩ := reduce_site_onto j
  exact (square_degree_at_lift L i).trans (square_degree_le i)

end
end PolymerGas.Point
