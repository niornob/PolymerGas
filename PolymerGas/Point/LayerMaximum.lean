import PolymerGas.Point.Series

/-! Choose a heaviest root separately at each size before summing. The number of possible roots need only be bounded for that size. -/

namespace PolymerGas.Point
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype J] [Nonempty J]

def sliceMass (s : Finset I) (w : I → ℝ) (P : J → I → Prop) (j : J) :=
  ∑ i ∈ s.filter (P j), w i

omit [Fintype J] [Nonempty J] in
theorem cover_mass (s : Finset I) (w : I → ℝ) (P : J → I → Prop) (u : Finset J)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, ∃ j ∈ u, P j i) :
    (∑ i ∈ s, w i) ≤ ∑ j ∈ u, sliceMass s w P j := by
  simp only [sliceMass,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j,hj,hp⟩ := h i hi
  exact le_trans (le_of_eq (if_pos hp : (if P j i then w i else (0:ℝ)) = w i).symm)
    (single_le_sum (f := fun z => if P z i then w i else 0)
      (fun z _ => by by_cases hz : P z i <;> simp [hz,hw i hi]) hj)

theorem layer_maximum (s : Finset I) (w : I → ℝ) (size : I → ℕ) (P : J → I → Prop)
    (u : ℕ → Finset J) (b : ℕ → ℝ) {C K : ℝ} (hc : 0 ≤ C)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, ∃ j ∈ u (size i), P j i)
    (hu : ∀ n, ((u n).card : ℝ) ≤ C * b n)
    (hm : ∀ R : ℕ → J, (∑ i ∈ s.filter (fun i => P (R (size i)) i), w i * b (size i)) ≤ K) :
    (∑ i ∈ s, w i) ≤ C * K := by
  let t (n : ℕ) := s.filter fun i => size i = n
  have hm' (n : ℕ) : ∃ j, ∀ k, sliceMass (t n) w P k ≤ sliceMass (t n) w P j := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (sliceMass (t n) w P) univ_nonempty
    exact ⟨j,fun k => hj k (mem_univ _)⟩
  choose R hR using hm'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm R) hc)
  let A := s.image size
  have hs : ∀ i ∈ s, size i ∈ A := fun i hi => mem_image_of_mem size hi
  rw [← sum_fiberwise_of_maps_to hs,
    ← sum_fiberwise_of_maps_to (show ∀ i ∈ s.filter (fun i => P (R (size i)) i), size i ∈ A from
      fun i hi => hs i (mem_filter.mp hi).1),mul_sum]
  refine sum_le_sum fun n _ => ?_
  have hw' : ∀ i ∈ t n, 0 ≤ w i := fun i hi => hw i (mem_filter.mp hi).1
  refine (cover_mass (t n) w P (u n) hw' ?_).trans ?_
  · intro i hi
    obtain ⟨his,he⟩ := mem_filter.mp hi
    rw [← he]
    exact h i his
  refine (sum_le_sum (fun j _ => hR n j)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hnn : 0 ≤ sliceMass (t n) w P (R n) :=
    sum_nonneg fun i hi => hw' i (mem_filter.mp hi).1
  refine (mul_le_mul_of_nonneg_right (hu n) hnn).trans_eq ?_
  have he : (s.filter (fun i => P (R (size i)) i)).filter (fun i => size i = n) =
      (t n).filter (P (R n)) := by
    ext i
    by_cases hi : size i = n <;> simp [t,hi]
  rw [he,mul_assoc,mul_comm (b n),sliceMass,sum_mul]
  exact congrArg (C * ·) (sum_congr rfl fun i hi => by rw [(mem_filter.mp (mem_filter.mp hi).1).2])

end
end PolymerGas.Point
