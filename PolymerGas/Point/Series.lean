import PolymerGas.Activity.Geometric

/-! The first active edge is mandatory in the third rooted sum. The two other counts can vanish. -/

namespace PolymerGas.Point
open Finset
open scoped Classical
noncomputable section

variable {I : Type}

theorem geometric_fibers (s : Finset I) (w : I → ℝ) (index : I → ℕ) {q C : ℝ} {a : ℕ}
    (hq : 0 ≤ q) (hl : q < 1) (hc : 0 ≤ C) (ha : ∀ i ∈ s, a ≤ index i)
    (hw : ∀ n (t : Finset I), t ⊆ s → (∀ i ∈ t, index i = n) → (∑ i ∈ t, w i) ≤ C * q^n) :
    (∑ i ∈ s, w i) ≤ C * (q^a / (1-q)) := by
  have maps : ∀ i ∈ s, index i ∈ s.image index := fun i hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine (Finset.sum_le_sum (fun n _ => hw n _ (Finset.filter_subset _ _)
    (fun _ hi => (Finset.mem_filter.mp hi).2))).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Activity.geometric_cut hq hl a _ ?_) hc
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
  exact ha i hi

theorem three_rates (s : Finset I) (w : I → ℝ) (V K F : I → ℕ) {Q U X C : ℝ}
    (hq : 0 ≤ Q) (hq' : Q < 1) (hu : 0 ≤ U) (hu' : U < 1) (hx : 0 ≤ X) (hx' : X < 1)
    (hc : 0 ≤ C) (hk : ∀ i ∈ s, 1 ≤ K i)
    (hw : ∀ v k n (t : Finset I), t ⊆ s → (∀ i ∈ t, V i = v) → (∀ i ∈ t, K i = k) →
      (∀ i ∈ t, F i = n) → (∑ i ∈ t, w i) ≤ C * Q^v * U^k * X^n) :
    (∑ i ∈ s, w i) ≤ C / ((1-Q)*(1-X)) * U / (1-U) := by
  have hQ := sub_pos.mpr hq'
  have hU := sub_pos.mpr hu'
  have hX := sub_pos.mpr hx'
  refine (geometric_fibers s w K hu hu' (C := C / ((1-Q)*(1-X))) (by positivity) hk ?_).trans_eq ?_
  · intro k t ht hkt
    refine (geometric_fibers t w V hq hq' (C := C * U^k / (1-X)) (by positivity)
      (fun _ _ => Nat.zero_le _) ?_).trans_eq ?_
    · intro v b hb hv
      refine (geometric_fibers b w F hx hx' (C := C * Q^v * U^k) (by positivity)
        (fun _ _ => Nat.zero_le _) ?_).trans_eq ?_
      · intro n u hbu hf
        exact hw v k n u ((hbu.trans hb).trans ht) (fun i hi => hv i (hbu hi))
          (fun i hi => hkt i (hb (hbu hi))) hf
      · ring
    · simp only [div_eq_mul_inv,mul_inv]
      ring
  · ring

end
end PolymerGas.Point
