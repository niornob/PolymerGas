import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators

/-! Drop constraints between sites while preserving the complete label at each site. -/

namespace PolymerGas.Activity
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

theorem projected_product (S : Finset X) (f : X → ∀ i, Y i) (w : ∀ i, Y i → ℝ)
    (hinj : Set.InjOn f S) (hw : ∀ i y, 0 ≤ w i y) :
    (∑ x ∈ S, ∏ i, w i (f x i)) ≤
      ∏ i, ∑ y ∈ S.image (fun x => f x i), w i y := by
  let W := fun (i : I) (y : Y i) => if y ∈ S.image (fun x => f x i) then w i y else 0
  have he (i : I) : ∑ y ∈ S.image (fun x => f x i), w i y = ∑ y, W i y := by
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp
  simp_rw [he]
  rw [Fintype.prod_sum]
  calc
    _ = ∑ y ∈ S.image f, ∏ i, W i (y i) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.prod_congr rfl fun i _ =>
        (if_pos (Finset.mem_image_of_mem (fun z => f z i) hx)).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro y _ _
      apply Finset.prod_nonneg
      intro i _
      unfold W
      split
      · apply hw
      · exact le_rfl

end
end PolymerGas.Activity
