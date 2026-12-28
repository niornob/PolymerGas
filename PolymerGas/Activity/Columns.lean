import PolymerGas.Activity.Profile
import PolymerGas.Activity.Counting

/-! The number of columns charged a convexity allowance is at most the
number of possible facets of the occupied horizontal sites. -/

namespace PolymerGas.Activity
open scoped Classical
noncomputable section

variable {M m N k : ℕ} [NeZero M] [NeZero m] [NeZero N] {β τ Jmin : ℝ} {t : ZMod M → ℝ}
    {X H A : Type} [Fintype H] [Fintype A] (b : H → ZMod m) (face : H → Finset A)

def incident (a : A) := Finset.univ.filter fun i => ∃ j, b j = i ∧ a ∈ face j

theorem charged_columns (hf : ∀ j, (face j).card ≤ 2*k) :
    (Finset.univ.filter fun a => 0 ∈ incident b face a).card ≤ 2*k * Fintype.card H := by
  have sub : (Finset.univ.filter fun a => 0 ∈ incident b face a) ⊆
      Finset.univ.biUnion face := by
    intro a ha
    obtain ⟨j,_,hj⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
  rw [mul_comm, ← Finset.card_univ]
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => hf j))

variable (R : A → Finset (ZMod m)) (J : A → ℝ) (d : Bool)

theorem vertical_total (ht : Durations m t β τ) (hb : 0 < β) (hj : 0 ≤ Jmin) (hJ : ∀ a, Jmin ≤ J a)
    (hf : ∀ j, (face j).card ≤ 2*k) (S : Finset X) (v : X → A → ZMod M → ZMod N)
    (hi : Set.InjOn v S) (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ a, step d (v x a) = step d (v y a))
    (hr : ∀ x ∈ S, ∀ a, Matches d (incident b face a) (R a) (v x a)) :
    (∑ x ∈ S, ∏ a, cost t (J a) (v x a)) ≤
      (N * Real.exp (-Jmin * τ/2)) ^ (∑ a, (R a).card) *
        allowance N β Jmin ^ (2*k * Fintype.card H) := by
  let L := (N : ℝ) * Real.exp (-Jmin * τ/2)
  let c := allowance N β Jmin
  refine (projected_product S v (fun a => cost t (J a)) hi (fun _ _ => (Real.exp_pos _).le)).trans ?_
  calc
    _ ≤ ∏ a, L ^ (R a).card * (if 0 ∈ incident b face a then c else 1) := by
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
      intro a _
      refine column_mass _ ht hb hj (hJ a) (d := d) ?_ ?_
      · intro x hx y hy
        obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
        exact hu x hx' y hy' a
      · intro x hx
        obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
        exact hr x hx' a
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (allowance_one N β Jmin)
        (charged_columns b face hf)) (by unfold L; positivity)

end
end PolymerGas.Activity
