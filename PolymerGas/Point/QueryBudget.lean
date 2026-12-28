import PolymerGas.Point.Propagation
import PolymerGas.Gas.Rooted

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (G : Contact I)

def queries (r : I) (s : Finset I) : Finset I :=
  insert r (s.biUnion fun i => Finset.univ.filter fun j => G.meet i j ∧ j ≠ i)

theorem queries_card {Δ : ℕ} (hd : G.DegreeLE Δ) (r : I) (s : Finset I) :
    (queries G r s).card ≤ Δ * s.card + 1 := by
  classical
  unfold queries
  calc
    (insert r (s.biUnion fun i => Finset.univ.filter fun j => G.meet i j ∧ j ≠ i)).card
        ≤ (s.biUnion fun i => Finset.univ.filter fun j => G.meet i j ∧ j ≠ i).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ s.card * Δ + 1 := by
      exact Nat.add_le_add_right
        (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => by
          calc
            (Finset.univ.filter fun j => G.meet i j ∧ j ≠ i).card
                = Fintype.card (G.Neighbor i) := by
                    simp [Gas.Contact.Neighbor, Fintype.card_subtype]
            _ ≤ Δ := hd i)) 1
    _ = Δ * s.card + 1 := by rw [Nat.mul_comm s.card Δ]

theorem query_neighbor {r i j : I} {s : Finset I} (hi : i ∈ s)
    (h : G.meet i j) (hne : j ≠ i) : j ∈ queries G r s := by
  classical
  simp only [queries, Finset.mem_insert, Finset.mem_biUnion]
  right
  exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hne⟩⟩

end
end PolymerGas.Point
