import PolymerGas.Activity.Candidates
import PolymerGas.Activity.Scalar

/-! Sum over possible roots only after fixing the size. No distinguished
root has to be chosen consistently across different interactions. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {I A : Type} (U : I → Finset A) (z : I → ℂ) (D : ℕ) (b : ℝ)

/-- The rooted estimate on arbitrary subfamilies permits both size and
interaction restrictions without recounting any internal histories. -/
def RootBound : Prop := ∀ (S : Finset I) (a : A) (n : ℕ) (_ : 1 ≤ n),
    (∀ i ∈ S, a ∈ U i ∧ (U i).card = n) →
    ∑ i ∈ S, ‖z i‖ ≤ growth D ^ (n-1) * b ^ n

theorem layer_sum (h : RootBound U z D b) (S : Finset I) (V : Finset A) (n : ℕ)
    (hn : 1 ≤ n) (hs : ∀ i ∈ S, (U i).card = n)
    (hv : ∀ i ∈ S, ∃ a ∈ U i, a ∈ V) :
    (∑ i ∈ S, ‖z i‖) ≤ V.card * (growth D ^ (n-1) * b ^ n) := by
  calc
    _ ≤ ∑ i ∈ S, ∑ a ∈ V, if a ∈ U i then ‖z i‖ else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨a,ha,ha'⟩ := hv i hi
      have hh := Finset.single_le_sum (s := V) (f := fun a => if a ∈ U i then ‖z i‖ else 0)
        (fun _ _ => by dsimp only; split <;> simp) ha'
      simpa only [if_pos ha] using hh
    _ ≤ _ := by
      rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_filter]
      exact h _ a n hn fun i hi => ⟨(Finset.mem_filter.mp hi).2,hs i (Finset.mem_filter.mp hi).1⟩

def sizeIndex {A : Type} (s : Finset A) := s.card - 1

theorem by_size {w : I → ℝ} (S : Finset I) (g : ℕ → ℝ)
    (hu : ∀ i ∈ S, (U i).Nonempty)
    (h : ∀ n : ℕ, ∀ T : Finset I, T ⊆ S → (∀ i ∈ T, (U i).card = n+1) →
      (∑ i ∈ T, w i) ≤ g n) :
    (∑ i ∈ S, w i) ≤ ∑ n ∈ S.image (fun i => sizeIndex (U i)), g n := by
  let f := fun i => sizeIndex (U i)
  have hm : ∀ i ∈ S, f i ∈ S.image f := fun i hi => Finset.mem_image_of_mem f hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_le_sum
  intro n _
  apply h n _ (Finset.filter_subset _ _)
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  have hp := Finset.card_pos.mpr (hu i hi)
  unfold f sizeIndex at he
  omega

end
end PolymerGas.Activity
