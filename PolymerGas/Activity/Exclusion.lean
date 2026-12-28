import PolymerGas.Activity.Split

/-! Separate validity of the large part from cross-exclusions. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {G : Grid X D L} {T : TimeBlocks M m} {d : Bool} {p : ℤ}

theorem joined_iff {S : Finset (Spacetime.Col X (p+1) M)} (hS : S ⊆ large G T d p)
    (s : Little G T d p) :
    Good (Apart G T d p) (joined S s) ↔ Good (Apart G T d p) S ∧ Clear S s := by
  constructor
  · intro h
    refine ⟨fun i hi j hj hn => h i (Finset.mem_union_left _ hi) j
      (Finset.mem_union_left _ hj) hn,?_⟩
    intro x hx i hi
    have hu := Finset.mem_image_of_mem (Subtype.val : Small G T d p → _) hi
    exact h x (Finset.mem_union_left _ hx) i.val (Finset.mem_union_right _ hu)
      (fun he => Finset.disjoint_left.mp (split_disjoint hS s) (he ▸ hx) hu)
  · rintro ⟨hg,hc⟩ x hx y hy hn
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hg _ hx _ hy hn
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact hc _ hx i hi
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact fun a b ha hb he => hc _ hy i hi b a hb ha ((G.fineContact T d (p+1)).symm he)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact s.property i hi j hj (fun he => hn (congrArg Subtype.val he))

omit [NeZero N] in
theorem cross_product (S : Finset (Spacetime.Col X (p+1) M)) (s : Little G T d p) :
    (∏ i ∈ s.val, ∏ x ∈ S, exclude x i) = if Clear S s then 1 else 0 := by
  split
  · next hc =>
      exact Finset.prod_eq_one fun i hi => Finset.prod_eq_one fun x hx =>
        if_pos (hc x hx i hi)
  · next hc =>
      unfold Clear at hc
      push Not at hc
      obtain ⟨x,hx,i,hi,he⟩ := hc
      exact Finset.prod_eq_zero hi (Finset.prod_eq_zero hx (if_neg he))

theorem joined_prod {S : Finset (Spacetime.Col X (p+1) M)} (hS : S ⊆ large G T d p)
    (s : Little G T d p) (f : Spacetime.Col X (p+1) M → ℂ) :
    (∏ x ∈ joined S s, f x) = (∏ x ∈ S, f x) * ∏ i ∈ s.val, f i.val := by
  rw [joined,Finset.prod_union (split_disjoint hS s),Finset.prod_image Subtype.val_injective.injOn]

theorem joined_sum {S : Finset (Spacetime.Col X (p+1) M)} (hS : S ⊆ large G T d p)
    (s : Little G T d p) {A : Type} [AddCommMonoid A] (f : Spacetime.Col X (p+1) M → A) :
    (∑ x ∈ joined S s, f x) = (∑ x ∈ S, f x) + ∑ i ∈ s.val, f i.val := by
  rw [joined,Finset.sum_union (split_disjoint hS s),Finset.sum_image Subtype.val_injective.injOn]

end
end PolymerGas.Activity
