import PolymerGas.Cluster.Graph

/-! The first two nontrivial connected coefficients, with no injectivity restriction. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} (ζ : P → P → ℂ)

theorem phi_two (u : Fin 2 → P) :
    phi ζ u Finset.univ = ζ (u 0) (u 1) := by
  have he : edges (Finset.univ : Finset (Fin 2)) = {(0,1)} := by decide
  have h : Spans (Finset.univ : Finset (Fin 2)) {(0,1)} := by
    intro x _ y _ c hc
    have hh : c 0 = c 1 := hc (0,1) (by simp)
    fin_cases x <;> fin_cases y <;> simp_all
  have hn : ¬ Spans (Finset.univ : Finset (Fin 2)) ∅ := by
    intro hs
    exact absurd (hs 0 (by simp) 1 (by simp) (fun i => decide (i = 0)) (by simp)) (by decide)
  have hp : ({(0,1)} : Finset (Fin 2 × Fin 2)).powerset = {∅,{(0,1)}} := by decide
  simp [phi, connected, he, hp, Finset.filter_insert,
    Finset.filter_singleton, h, hn, edgeWeight]

private theorem spans_three (g : Finset (Fin 3 × Fin 3)) (hg : g ⊆ edges Finset.univ) :
    Spans Finset.univ g ↔
      ((0,1) ∈ g ∨ (0,2) ∈ g) ∧ ((0,1) ∈ g ∨ (1,2) ∈ g) ∧ ((0,2) ∈ g ∨ (1,2) ∈ g) := by
  have he : edges (Finset.univ : Finset (Fin 3)) = {(0,1),(0,2),(1,2)} := by decide
  rw [he] at hg
  constructor
  · intro hs
    have hcut (i j : Fin 3) (hne : j ≠ i) : ∃ e ∈ g, e.1 = i ∨ e.2 = i := by
      by_contra! h
      have hh := hs i (by simp) j (by simp) (fun x => decide (x = i)) (by
        intro e he
        simp [(h e he).1, (h e he).2])
      simp [hne] at hh
    have h' (i j : Fin 3) (hne : j ≠ i) :
        ((0,1) ∈ g ∧ (0 = i ∨ 1 = i)) ∨ ((0,2) ∈ g ∧ (0 = i ∨ 2 = i)) ∨
          ((1,2) ∈ g ∧ (1 = i ∨ 2 = i)) := by
      obtain ⟨e,he,h⟩ := hcut i j hne
      have hh := hg he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      · exact Or.inl ⟨he,h⟩
      · exact Or.inr (Or.inl ⟨he,h⟩)
      · exact Or.inr (Or.inr ⟨he,h⟩)
    exact ⟨by simpa using h' 0 1 (by decide), by simpa using h' 1 0 (by decide),
      by simpa using h' 2 0 (by decide)⟩
  · intro h x _ y _ c hc
    have h01 : (0,1) ∈ g → c 0 = c 1 := hc (0,1)
    have h02 : (0,2) ∈ g → c 0 = c 2 := hc (0,2)
    have h12 : (1,2) ∈ g → c 1 = c 2 := hc (1,2)
    have h0 : c 0 = c 1 ∧ c 0 = c 2 := by grind
    fin_cases x <;> fin_cases y <;> simp [h0.1, ← h0.2]

private theorem three_graphs :
    connected (Finset.univ : Finset (Fin 3)) =
      {{(0,1),(0,2)}, {(0,1),(1,2)}, {(0,2),(1,2)}, {(0,1),(0,2),(1,2)}} := by
  let d : Finset (Fin 3 × Fin 3) := {(0,1),(0,2),(1,2)}
  have he : edges (Finset.univ : Finset (Fin 3)) = d := by decide
  have hh : connected (Finset.univ : Finset (Fin 3)) = d.powerset.filter (fun g =>
      ((0,1) ∈ g ∨ (0,2) ∈ g) ∧ ((0,1) ∈ g ∨ (1,2) ∈ g) ∧ ((0,2) ∈ g ∨ (1,2) ∈ g)) := by
    ext g
    rw [mem_connected, Finset.mem_filter, Finset.mem_powerset, ← he]
    exact and_congr_right (spans_three g)
  rw [hh]
  decide

theorem phi_three (u : Fin 3 → P) :
    phi ζ u Finset.univ =
      ζ (u 0) (u 1) * ζ (u 0) (u 2) + ζ (u 0) (u 1) * ζ (u 1) (u 2) +
      ζ (u 0) (u 2) * ζ (u 1) (u 2) + ζ (u 0) (u 1) * ζ (u 0) (u 2) * ζ (u 1) (u 2) := by
  rw [phi, if_pos Finset.univ_nonempty, three_graphs]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert,
    Finset.prod_singleton, edgeWeight]
  ring

end
end PolymerGas.Cluster
