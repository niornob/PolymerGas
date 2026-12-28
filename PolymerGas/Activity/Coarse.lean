import PolymerGas.Activity.Columns
import PolymerGas.Activity.SiteMass

/-! The sum over all label assignments on a prescribed retained support.
The hypotheses isolate the two consequences of the boundary equations and
allow additional restrictions on the gas. No independence is assumed. -/

namespace PolymerGas.Activity
open scoped Classical
noncomputable section

variable {M m N k : ℕ} [NeZero M] [NeZero m] [NeZero N] {β τ Jmin s : ℝ} {t u : ZMod M → ℝ}
    {X H A : Type} [Fintype H] [Fintype A] (b : H → ZMod m) (face : H → Finset A)
    (R : A → Finset (ZMod m)) (J : A → ℝ) (d : Bool) (w : H → ZMod M → ZMod N → ℂ)

theorem coarse_activity (ht : Durations m t β τ) (hu : Durations m u β τ)
    (hb : 0 < β) (hj : 0 ≤ Jmin) (hJ : ∀ a, Jmin ≤ J a) (hs : 0 ≤ s)
    (hw : ∀ j, SliceBound t s (w j)) (hf : ∀ j, (face j).card ≤ 2*k)
    (S : Finset X) (f : X → ∀ j, History M N (b j)) (v : X → A → ZMod M → ZMod N)
    (hi : Set.InjOn (fun x => (f x,v x)) S)
    (hn : ∀ x ∈ S, ∀ j, f x j ≠ 0)
    (he : ∀ x ∈ S, ∀ y ∈ S, f x = f y → ∀ a, step d (v x a) = step d (v y a))
    (hr : ∀ x ∈ S, ∀ a, Matches d (incident b face a) (R a) (v x a)) :
    (∑ x ∈ S, (∏ j, siteMass (b j) (w j) (f x j)) * ∏ a, cost u (J a) (v x a)) ≤
      (N * Real.exp (-Jmin * τ/2)) ^ (∑ a, (R a).card) *
        ((Real.exp (2*τ*s) - 1) * allowance N β Jmin ^ (2*k)) ^ Fintype.card H := by
  let L := (N * Real.exp (-Jmin * τ/2)) ^ (∑ a, (R a).card)
  let C := allowance N β Jmin ^ (2*k * Fintype.card H)
  let W := fun y : (∀ j, History M N (b j)) => ∏ j, siteMass (b j) (w j) (y j)
  have hW (y) : 0 ≤ W y := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have maps : ∀ x ∈ S, f x ∈ S.image f := fun x hx => Finset.mem_image_of_mem f hx
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ y ∈ S.image f, W y * (L*C) := by
      apply Finset.sum_le_sum
      intro y _
      let T := S.filter fun x => f x = y
      have hy (x) (hx : x ∈ T) := Finset.mem_filter.mp hx
      have eq (x) (hx : x ∈ T) (z) (hz : z ∈ T) := (hy x hx).2.trans (hy z hz).2.symm
      have hv : Set.InjOn v T := fun x hx z hz e =>
        hi (hy x hx).1 (hy z hz).1 (Prod.ext (eq x hx z hz) e)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (vertical_total b face R J d hu hb hj hJ hf T v hv
          (fun x hx z hz => he x (hy x hx).1 z (hy z hz).1 (eq x hx z hz))
          (fun x hx => hr x (hy x hx).1)) (hW y))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(hy x hx).2]
    _ ≤ (Real.exp (2*τ*s) - 1) ^ Fintype.card H * (L*C) := by
      rw [← Finset.sum_mul]
      have hC := allowance_one N β Jmin
      refine mul_le_mul_of_nonneg_right (horizontal_total b w ht hs hw _ ?_) ?_
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact hn x hx
      · unfold L C
        have : 0 ≤ allowance N β Jmin := zero_le_one.trans hC
        positivity
    _ = _ := by
      unfold L C
      rw [pow_mul, mul_pow (Real.exp _ - 1)]
      ring

end
end PolymerGas.Activity
