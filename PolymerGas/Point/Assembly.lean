import PolymerGas.Point.Restriction

/-! The local constraints are preserved by compatible unions. Only the two global homology tests remain. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N))

theorem legal_add {G : Contact (Site X)} {x y : Field X} (hx : Legal X x)
    (hy : Legal X y) (ha : G.Apart x y) : Legal X (x+y) := by
  constructor
  · intro i
    rw [Pi.add_apply]
    by_cases h : x i = 0
    · rw [h,zero_add]
      exact hy.shape i
    · have he : y i = 0 := by_contra fun hn => ha i i h hn (G.self i)
      rw [he,add_zero]
      exact hx.shape i
  · change (powersOf X x).1 + (powersOf X y).1 = X.d 0 (labels X x + labels X y)
    rw [map_add,hx.shift,hy.shift]
  · change X.boundary 0 ((powersOf X x).2 + (powersOf X y).2) = 0
    rw [map_add,hx.boundary,hy.boundary,add_zero]
  · change X.d ((0:ℤ)+1+1) (flux X x + flux X y) = 0
    rw [map_add,hx.closed,hy.closed,add_zero]

theorem legal_union {G : Contact (Site X)} {I : Type} (s : Finset I) (f : I → Field X)
    (hf : ∀ i ∈ s, Legal X (f i))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Apart (f i) (f j)) :
    Legal X (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact legal_zero X
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hm := Finset.mem_insert_self i s
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    refine legal_add X (G := G) (hf i hm)
      (ih (fun j hj => hf j (hs hj)) (fun j hj k hk => ha j (hs hj) k (hs hk))) ?_
    intro a b h₁ h₂ hab
    apply h₂
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_contra hn
    exact ha i hm j (hs hj) (fun h => hi (h ▸ hj)) a b h₁ hn hab

/-- The empty matrix lets us use the contact decomposition on unrestricted marked fields.
The actual equations enter through Legal. -/
def noRows : Matrix Empty (Site X) (Mark N) := 0

theorem no_rows_local (G : Contact (Site X)) : G.LocalRows (noRows X) :=
  fun i => nomatch i

def unconstrained (x : Field X) : Contact.Cycle (noRows X) :=
  ⟨x, LinearMap.mem_ker.mpr (by funext i; exact nomatch i)⟩

abbrev Compatible (G : Contact (Site X)) :=
  {s : G.Family (noRows X) // ∀ a ∈ s.val, Legal X a.val}

def components {G : Contact (Site X)} (hG : LocalGraph X G) :
    {x : Field X // Legal X x} ≃ Compatible X G where
  toFun x := ⟨Contact.decompose (no_rows_local X G) (unconstrained X x.val), by
    intro a ha
    obtain ⟨i,_,he⟩ := (Contact.mem_decompose (no_rows_local X G) _ a).mp ha
    rw [← he]
    exact piece_legal X hG x.property i⟩
  invFun s := ⟨(Contact.assemble s.val).val,
    legal_union X s.val.val (fun a => a.val) s.property s.val.property⟩
  left_inv x := Subtype.ext (congrArg (fun z : Contact.Cycle (noRows X) => z.val)
    (Contact.assemble_decompose (no_rows_local X G) (unconstrained X x.val)))
  right_inv s := Subtype.ext (Contact.decompose_assemble (no_rows_local X G) s.val)

end
end PolymerGas.Point
