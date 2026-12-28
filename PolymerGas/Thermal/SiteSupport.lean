import PolymerGas.Thermal.InsideAlgebra

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {I : Type} (X : I → Type) (S : Finset I)

def siteSplit : (∀ i, X i) ≃ (∀ i : S, X i) × (∀ i : {i // i ∉ S}, X i) :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) X

variable {X S} [Fintype I] [DecidableEq I] [∀ i, DecidableEq (X i)]

def Supported (S : Finset I) (M : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∃ T, M = insideLift (siteSplit X S) T

/-- Across the cut at S, every operator on a disjoint set B has
the identity as its first tensor factor. -/
theorem supported_outside {B : Finset I} {M : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (h : Supported B M) (hd : Disjoint S B) :
    ∃ U, M = outsideLift (siteSplit X S) U := by
  obtain ⟨T,rfl⟩ := h
  let r (x : ∀ i : {i // i ∉ S}, X i) (i : B) :=
    x ⟨i,fun hi => Finset.disjoint_left.mp hd hi i.property⟩
  let agree (x y : ∀ i : {i // i ∉ S}, X i) :=
    ∀ i : {i // i ∉ S}, i.val ∉ B → x i = y i
  refine ⟨Matrix.of fun x y => if agree x y then T (r x) (r y) else 0,?_⟩
  ext x y
  have he : (siteSplit X B x).2 = (siteSplit X B y).2 ↔
      (siteSplit X S x).1 = (siteSplit X S y).1 ∧
      agree (siteSplit X S x).2 (siteSplit X S y).2 := by
    constructor
    · intro hh
      refine ⟨funext fun i => ?_,fun i hi => ?_⟩
      · exact congrFun hh ⟨i,Finset.disjoint_left.mp hd i.property⟩
      · exact congrFun hh ⟨i,hi⟩
    · rintro ⟨h1,h2⟩
      funext i
      by_cases hi : i.val ∈ S
      · exact congrFun h1 ⟨i,hi⟩
      · exact h2 ⟨i,hi⟩ i.property
  simp only [insideLift,outsideLift,submatrix_apply,kroneckerMap_apply,of_apply,one_apply,he]
  split_ifs <;> simp_all [r,siteSplit]

end
end PolymerGas.Thermal
