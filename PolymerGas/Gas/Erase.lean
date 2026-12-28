import PolymerGas.Gas.Mixed

/-! Erasing a specified member injects the marked families into all families. -/

namespace PolymerGas.Gas
open scoped Classical

theorem containing_le {α : Type} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [Fintype {s : Finset α // Good R s}]
    (w : α → ℂ) (a : α) :
    (∑ s : {s : Finset α // Good R s},
      if a ∈ s.val then ∏ i ∈ s.val, ‖w i‖ else 0) ≤
      ‖w a‖ * ∑ s : {s : Finset α // Good R s}, ∏ i ∈ s.val, ‖w i‖ := by
  let A : Type := {s : Finset α // Good R s}
  let T : Finset A := Finset.univ.filter (fun s => a ∈ s.val)
  let eraseGood : A → A := fun s =>
    ⟨s.val.erase a, fun x hx y hy hxy =>
      s.property x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy⟩
  have erase_inj : Set.InjOn eraseGood (↑T : Set A) := by
    intro x hx y hy h
    have hxa : a ∈ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hya : a ∈ y.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have h' := congrArg (fun s : A => insert a s.val) h
    have hv : x.val = y.val := by
      simpa [eraseGood, Finset.insert_erase hxa, Finset.insert_erase hya] using h'
    exact Subtype.ext hv
  have hsum :
      (∑ s : A, if a ∈ s.val then ∏ i ∈ s.val, ‖w i‖ else 0) =
        ∑ x ∈ T, (∏ i ∈ (eraseGood x).val, ‖w i‖) * ‖w a‖ := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have hxa : a ∈ x.val := (Finset.mem_filter.mp hx).2
    simp [eraseGood, Finset.prod_erase_mul _ _ hxa]
  rw [hsum]
  have hsubset : T.image eraseGood ⊆ Finset.univ := Finset.subset_univ _
  have hnonneg (x : A) :
      0 ≤ (∏ i ∈ x.val, ‖w i‖) * ‖w a‖ := by positivity
  calc
    (∑ x ∈ T, (∏ i ∈ (eraseGood x).val, ‖w i‖) * ‖w a‖) =
        ∑ x ∈ T.image eraseGood, (∏ i ∈ x.val, ‖w i‖) * ‖w a‖ := by
          rw [Finset.sum_image erase_inj]
    _ ≤ ∑ x : A, (∏ i ∈ x.val, ‖w i‖) * ‖w a‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun x _ _ => hnonneg x)
    _ = ‖w a‖ * ∑ x : A, ∏ i ∈ x.val, ‖w i‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      exact mul_comm _ _

end PolymerGas.Gas
