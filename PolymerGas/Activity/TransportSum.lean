import PolymerGas.Activity.Split

/-! Push the surviving boundary class along an equivalence before decomposing it. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {G : Grid X D L} {T : TimeBlocks M m} {d : Bool} {p : ℤ}

theorem transport_sum {I J R A : Type} [Fintype I] [CommRing R]
    {B : Matrix J I R} {G : Contact I} (loc : G.LocalRows B)
    (e : A ≃ (I → R)) (v : Set A) [Fintype v] [Fintype (G.Family B)]
    (h : ∀ x ∈ v, B.mulVecLin (e x) = 0)
    (f : A → ℂ) (hf : ∀ x ∉ v, f x = 0) :
    ∑ x : v, f x.val = ∑ s : G.Family B, f (e.symm (Contact.assemble s).val) := by
  let pack := fun x : v => Contact.decompose loc (⟨e x.val,h x.val x.property⟩ : Contact.Cycle B)
  have inv (x : v) : e.symm (Contact.assemble (pack x)).val = x.val := by
    unfold pack
    rw [Contact.assemble_decompose]
    exact e.symm_apply_apply _
  have inj : Function.Injective pack := by
    intro x y he
    apply Subtype.ext
    rw [← inv x,← inv y,he]
  refine Fintype.sum_of_injective pack inj _ _ ?_ (fun x => congrArg f (inv x).symm)
  intro s hs
  apply hf
  intro hv
  apply hs
  refine ⟨⟨_,hv⟩,?_⟩
  have he : (⟨e (e.symm (Contact.assemble s).val),h _ hv⟩ : Contact.Cycle B) =
      Contact.assemble s := Subtype.ext (e.apply_symm_apply _)
  unfold pack
  rw [he,Contact.decompose_assemble]

omit [NeZero N] [NeZero L] [NeZero m] in
theorem roster_product (r : Full G T d p) (z : Spacetime.Col X (p+1) M → ℂ) :
    (∏ x ∈ roster r, z x) = ∏ i ∈ r.val, z i.val := by
  rw [roster,Finset.prod_image Subtype.val_injective.injOn]

omit [NeZero N] [NeZero L] [NeZero m] in
theorem roster_sum (r : Full G T d p) {A : Type} [AddCommMonoid A]
    (z : Spacetime.Col X (p+1) M → A) :
    (∑ x ∈ roster r, z x) = ∑ i ∈ r.val, z i.val := by
  rw [roster,Finset.sum_image Subtype.val_injective.injOn]

end
end PolymerGas.Activity
