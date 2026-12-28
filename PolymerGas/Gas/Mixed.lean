import PolymerGas.Gas.Ordered

/-! Hard-core exclusion within each species, and one factor per mixed pair. -/

namespace PolymerGas.Gas
open scoped Classical
noncomputable section

variable {α β : Type} (R : α → α → Prop) (S : β → β → Prop)
  (w : α → ℂ) (v : β → ℂ) (p : α → β → ℂ)

def compatible : α ⊕ β → α ⊕ β → Prop
  | .inl a, .inl b => R a b
  | .inr a, .inr b => S a b
  | _, _ => True

def directed : α ⊕ β → α ⊕ β → ℂ
  | .inl a, .inr b => p a b
  | _, _ => 1

def zeta : α ⊕ β → α ⊕ β → ℂ
  | .inl a, .inl b => if R a b then 0 else -1
  | .inr a, .inr b => if S a b then 0 else -1
  | .inl a, .inr b => p a b - 1
  | .inr b, .inl a => p a b - 1

theorem pair_factor (x y : α ⊕ β) :
    1 + zeta R S p x y =
      if compatible R S x y then directed p x y * directed p y x else 0 := by
  cases x <;> cases y <;> simp [zeta, compatible, directed] <;> split <;> simp_all

def tupleTerm (n : ℕ) (u : Fin n → α ⊕ β) : ℂ :=
  (∏ i, Sum.elim w v (u i)) *
    ∏ i, ∏ j with i < j, (1 + zeta R S p (u i) (u j))

abbrev Good (s : Finset α) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b

def setTerm (s : Finset (α ⊕ β)) : ℂ :=
  if Good R s.toLeft ∧ Good S s.toRight then
    (∏ a ∈ s.toLeft, w a) * (∏ b ∈ s.toRight, v b) *
      ∏ a ∈ s.toLeft, ∏ b ∈ s.toRight, p a b
  else 0

private theorem triangle {n : ℕ} (u : Fin n → α ⊕ β) :
    (∏ i, ∏ j with i < j, directed p (u i) (u j) * directed p (u j) (u i)) =
      ∏ i, ∏ j, directed p (u i) (u j) := by
  have hi (c : Prop) [Decidable c] (a b : ℂ) :
      (if c then a * b else 1) = (if c then a else 1) * (if c then b else 1) := by
    split <;> simp
  simp_rw [Finset.prod_filter, hi, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => if i < j then directed p (u j) (u i) else 1)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt.mpr hij.le]
  · cases h : u i <;> simp [directed]
  · simp [hij, not_lt.mpr hij.le]

variable [DecidableEq α] [DecidableEq β]

private theorem mixed_product {n : ℕ} (u : Fin n → α ⊕ β) (hu : Function.Injective u) :
    (∏ i, ∏ j, directed p (u i) (u j)) =
      ∏ a ∈ (Finset.univ.image u).toLeft, ∏ b ∈ (Finset.univ.image u).toRight, p a b := by
  let s := Finset.univ.image u
  calc
    _ = ∏ a ∈ s, ∏ b ∈ s, directed p a b := by
      unfold s
      simp_rw [Finset.prod_image hu.injOn]
    _ = _ := by
      rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
      simp_rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight s]
      simp [directed, s]

variable (hr : Symmetric R) (hs : Symmetric S) (ir : ∀ a, ¬ R a a) (is : ∀ b, ¬ S b b)
include hr hs ir is in
theorem compatible_iff {n : ℕ} (u : Fin n → α ⊕ β) :
    (∀ i j, i < j → compatible R S (u i) (u j)) ↔
      Function.Injective u ∧ Good R (Finset.univ.image u).toLeft ∧
        Good S (Finset.univ.image u).toRight := by
  constructor
  · intro h
    have both (i j) (hij : i ≠ j) : compatible R S (u i) (u j) := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact h i j hlt
      · have rev := h j i hlt
        have sym : Symmetric (compatible R S) := by
          intro a b hab
          cases a <;> cases b <;> first | exact hr hab | exact hs hab | trivial
        exact sym rev
    refine ⟨?_, ?_, ?_⟩
    · intro i j he
      by_contra hn
      have hh := both i j hn
      rw [he] at hh
      cases h' : u j <;> rw [h'] at hh
      · exact ir _ hh
      · exact is _ hh
    · intro a ha b hb hn
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp ha)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hb)
      have hh := both i j (fun he => hn (Sum.inl.inj (hi.symm.trans ((congrArg u he).trans hj))))
      rw [hi, hj] at hh
      exact hh
    · intro a ha b hb hn
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp ha)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp hb)
      have hh := both i j (fun he => hn (Sum.inr.inj (hi.symm.trans ((congrArg u he).trans hj))))
      rw [hi, hj] at hh
      exact hh
  · rintro ⟨hu, hR, hS⟩ i j hij
    have hi := Finset.mem_image_of_mem u (Finset.mem_univ i)
    have hj := Finset.mem_image_of_mem u (Finset.mem_univ j)
    have hn := hu.ne hij.ne
    cases ea : u i <;> cases eb : u j <;> rw [ea, eb] at hn <;> rw [ea] at hi <;> rw [eb] at hj
    · exact hR _ (Finset.mem_toLeft.mpr hi) _ (Finset.mem_toLeft.mpr hj) (fun h => hn (congrArg Sum.inl h))
    · trivial
    · trivial
    · exact hS _ (Finset.mem_toRight.mpr hi) _ (Finset.mem_toRight.mpr hj) (fun h => hn (congrArg Sum.inr h))

include hr hs ir is in
theorem tuple_eq_orderTerm {n : ℕ} (u : Fin n → α ⊕ β) :
    tupleTerm R S w v p n u = orderTerm (setTerm R S w v p) n u := by
  by_cases h : ∀ i j, i < j → compatible R S (u i) (u j)
  · obtain ⟨hu, hg⟩ := (compatible_iff R S hr hs ir is u).mp h
    have hp : (∏ i, ∏ j with i < j, (1 + zeta R S p (u i) (u j))) =
        ∏ i, ∏ j with i < j, directed p (u i) (u j) * directed p (u j) (u i) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j hj
      rw [pair_factor, if_pos (h i j (Finset.mem_filter.mp hj).2)]
    rw [tupleTerm, hp, triangle, mixed_product p u hu, orderTerm, if_pos hu, setTerm, if_pos hg]
    congr 1
    have hprod := Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight
      (Finset.univ.image u) (Sum.elim w v)
    rw [Finset.prod_image hu.injOn] at hprod
    exact hprod
  · have hn := mt (compatible_iff R S hr hs ir is u).mpr h
    push Not at h
    obtain ⟨i, j, hij, hbad⟩ := h
    have hz : (∏ i, ∏ j with i < j, (1 + zeta R S p (u i) (u j))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      rw [pair_factor, if_neg hbad]
    rw [tupleTerm, hz, mul_zero, orderTerm]
    split
    · next hu => rw [setTerm, if_neg (fun hg => hn ⟨hu, hg⟩)]
    · rfl

variable [Fintype α] [Fintype β]

theorem set_sum [Fintype {s : Finset α // Good R s}] [Fintype {t : Finset β // Good S t}] :
    (∑ s : {s : Finset α // Good R s}, ∑ t : {t : Finset β // Good S t},
      (∏ a ∈ s.val, w a) * (∏ b ∈ t.val, v b) * ∏ a ∈ s.val, ∏ b ∈ t.val, p a b) =
    ∑ u, setTerm R S w v p u := by
  let pack := fun z : {s : Finset α // Good R s} × {t : Finset β // Good S t} =>
    z.1.val.disjSum z.2.val
  have inj : Function.Injective pack := by
    intro x y he
    exact Prod.ext (Subtype.ext (by simpa [pack] using congrArg Finset.toLeft he))
      (Subtype.ext (by simpa [pack] using congrArg Finset.toRight he))
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective pack inj _ _ ?_ ?_
  · intro u hu
    apply if_neg
    rintro ⟨hs, ht⟩
    exact hu ⟨(⟨u.toLeft, hs⟩, ⟨u.toRight, ht⟩), Finset.toLeft_disjSum_toRight⟩
  · intro z
    simp only [pack, setTerm, Finset.toLeft_disjSum, Finset.toRight_disjSum]
    rw [if_pos ⟨z.1.property, z.2.property⟩]

include hr hs ir is in
theorem mixed_ordered [Fintype {s : Finset α // Good R s}] [Fintype {t : Finset β // Good S t}] :
    (∑ s : {s : Finset α // Good R s}, ∑ t : {t : Finset β // Good S t},
      (∏ a ∈ s.val, w a) * (∏ b ∈ t.val, v b) * ∏ a ∈ s.val, ∏ b ∈ t.val, p a b) =
    ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ * ∑ u, tupleTerm R S w v p n u := by
  rw [set_sum, unordered_eq_ordered]
  simp_rw [tuple_eq_orderTerm R S w v p hr hs ir is]

omit [Fintype α] [Fintype β] in
include hr hs ir is in
theorem tuple_zero {n : ℕ} (u : Fin n → α ⊕ β) (h : ¬ Function.Injective u) :
    tupleTerm R S w v p n u = 0 := by
  rw [tuple_eq_orderTerm R S w v p hr hs ir is, orderTerm, if_neg h]

include hr hs ir is in
theorem tuple_cutoff {n : ℕ} (u : Fin n → α ⊕ β) (h : Fintype.card (α ⊕ β) < n) :
    tupleTerm R S w v p n u = 0 := by
  rw [tuple_eq_orderTerm R S w v p hr hs ir is, order_zero _ h]

end
end PolymerGas.Gas
