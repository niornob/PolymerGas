import PolymerGas.Gas.Marked
import PolymerGas.Gas.RootWeight

/-! A union bound over the marked polymers gives the unnormalized rooted estimate. -/

namespace PolymerGas.Gas
open Contact
open scoped Classical
noncomputable section

section
variable {I I' J J' : Type} [Fintype I] [Fintype I'] {R : Type} [CommRing R]
    {G : Contact I} {H : Contact I'} {A : Matrix J I R} {B : Matrix J' I' R}
    (w : G.Polymer A → ℂ) (v : H.Polymer B → ℂ)
    [Fintype (G.Polymer A)] [Fintype (G.Family A)] [Fintype (H.Family B)]
    (f : G.Family A → H.Family B → ℂ)

theorem marked_union (hf : Dominated w v f) (L : Finset (G.Polymer A)) :
    (∑ s : G.Family A, ∑ t, if ∃ a ∈ L, a ∈ s.val then ‖f s t‖ else 0) ≤
      positive w * positive v * ∑ a ∈ L, ‖w a‖ := by
  calc
    _ ≤ ∑ s : G.Family A, ∑ t, ∑ a ∈ L, if a ∈ s.val then ‖f s t‖ else 0 := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
      split
      · next h =>
        obtain ⟨a, ha, hs⟩ := h
        have hle := Finset.single_le_sum (f := fun i => if i ∈ s.val then ‖f s t‖ else 0)
          (fun i _ => by dsimp only; split <;> simp) ha
        simpa only [if_pos hs] using hle
      · exact Finset.sum_nonneg fun _ _ => by split <;> simp
    _ = ∑ a ∈ L, ∑ s : G.Family A, ∑ t, if a ∈ s.val then ‖f s t‖ else 0 := by
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => (marked_left w v f hf a).trans_eq (mul_comm _ _)

end

variable {I I' J J' : Type} [Fintype I] [Fintype I'] {N : ℕ} [NeZero N]
    {G : Contact I} {H : Contact I'} {A : Matrix J I (ZMod N)} {B : Matrix J' I' (ZMod N)}
    (w : G.Polymer A → ℂ) (v : H.Polymer B → ℂ)
    [Fintype (G.Polymer A)] [Fintype (G.Family A)] [Fintype (H.Family B)]
    (f : G.Family A → H.Family B → ℂ)

variable [DecidableEq I] {Δ : ℕ}

/-- Choose either species as the first one, transposing the summand if needed. -/
theorem majorant_rooted (hf : Dominated w v f) (hd : G.DegreeLE Δ)
    (u : I) (r : ℕ) (hr : 1 ≤ r) (t : ℝ) (ht : 0 ≤ t)
    (hw : ∀ a, ‖w a‖ ≤ t ^ (occupied a).card) (hlt : growth N Δ * t < 1) :
    (∑ s : G.Family A, ∑ e,
      if ∃ a ∈ s.val, a.val u ≠ 0 ∧ r ≤ (occupied a).card then ‖f s e‖ else 0) ≤
      positive w * positive v * ((growth N Δ * t) ^ r / (1 - growth N Δ * t)) := by
  have h := rooted_polymer_weight hd u r hr w t ht hw hlt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (mul_nonneg (positive_nonneg w) (positive_nonneg v)))
  refine le_trans ?_ (marked_union w v f hf _)
  refine le_of_eq (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e _ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

end
end PolymerGas.Gas
