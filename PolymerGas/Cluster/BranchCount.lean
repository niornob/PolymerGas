import PolymerGas.Cluster.Roots
import Mathlib.Data.Nat.Choose.Multinomial

/-! Factorial cancellation for ordered branches and the isolated root. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

/-- Write branch size as one plus the number of vertices other than its root.
The multinomial coefficient distributes the labels, then each branch chooses a root. -/
theorem branch_count {I : Type} (s : Finset I) (m : I → ℕ) :
    (((∑ i ∈ s, (m i + 1)).factorial : ℝ)⁻¹ *
      Nat.multinomial s (fun i => m i + 1)) * (∏ i ∈ s, ((m i : ℝ) + 1)) =
      ∏ i ∈ s, ((m i).factorial : ℝ)⁻¹ := by
  have he : (∏ i ∈ s, ((m i : ℝ) + 1)) * (∏ i ∈ s, ((m i).factorial : ℝ)) *
      Nat.multinomial s (fun i => m i + 1) = ((∑ i ∈ s, (m i + 1)).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec s (fun i => m i + 1))
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.factorial_succ, Nat.cast_add, Nat.cast_one] using h
  have hpos : 0 < ∏ i ∈ s, ((m i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib, mul_assoc, ← div_eq_inv_mul, div_eq_iff (by positivity),
    ← div_eq_inv_mul, eq_div_iff hpos.ne']
  exact Eq.trans (by ac_rfl) he

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

theorem root_zero (x : P) : rootTerm ζ z a x 0 = 1 := by
  have he : edges (Finset.univ : Finset (Fin 1)) = ∅ := by decide
  have hs : Spans (Finset.univ : Finset (Fin 1)) ∅ := by
    intro i _ j _ c _
    rw [Subsingleton.elim i j]
  have hf : Forest (∅ : Finset (Fin 1 × Fin 1)) := by simp [Forest]
  have ht : trees (Finset.univ : Finset (Fin 1)) = {∅} := by
    simp only [trees, connected, he, Finset.powerset_empty, Finset.filter_singleton, hs, hf, if_true]
  have hu : Finset.univ.filter (fun u : Fin 1 → P => u 0 = x) = {fun _ => x} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext fun i => (congrArg u (Subsingleton.elim i 0)).trans h,
      fun h => congrFun h 0⟩
  rw [rootTerm, hu, Finset.sum_singleton, ht]
  simp

end
end PolymerGas.Cluster
