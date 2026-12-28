import PolymerGas.Cubical.Degree

namespace PolymerGas.Thermal
open Gas
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] (G : Contact I)

def collar (s : Finset I) : Finset I :=
  Finset.univ.filter (fun j => ∃ i ∈ s, G.meet i j)

theorem mem_collar (s : Finset I) (j : I) :
    j ∈ collar G s ↔ ∃ i ∈ s, G.meet i j := by
  simp [collar]

theorem collar_card [DecidableEq I] {Δ : ℕ} (hd : G.DegreeLE Δ) (s : Finset I) :
    (collar G s).card ≤ s.card * (Δ + 1) := by
  classical
  have heq : collar G s = s.biUnion (fun i => Finset.univ.filter fun j => G.meet i j) := by
    ext j
    simp [collar]
  rw [heq]
  calc
    (s.biUnion fun i => Finset.univ.filter fun j => G.meet i j).card ≤ s.card * (Δ + 1) := by
      apply Finset.card_biUnion_le_card_mul
      intro i hi
      let N : Finset I := Finset.univ.filter fun j => G.meet i j ∧ j ≠ i
      have hsub : (Finset.univ.filter fun j => G.meet i j) ⊆ insert i N := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases hji : j = i
        · simp [hji]
        · simp only [Finset.mem_insert]
          right
          simp [N, hj, hji]
      calc
        (Finset.univ.filter fun j => G.meet i j).card ≤ (insert i N).card :=
          Finset.card_le_card hsub
        _ ≤ N.card + 1 := Finset.card_insert_le _ _
        _ = Fintype.card (G.Neighbor i) + 1 := by
          simp [N, Gas.Contact.Neighbor, Fintype.card_subtype]
        _ ≤ Δ + 1 := Nat.add_le_add_right (hd i) 1

end
end PolymerGas.Thermal
