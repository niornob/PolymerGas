import PolymerGas.Thermal.SiteSupport

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {α : Type}
    (F : α → Matrix (∀ i, X i) (∀ i, X i) ℂ) (S : α → Finset I)

theorem outside_product (A : Finset I) (l : List α)
    (hs : ∀ i, Supported (S i) (F i)) (hd : ∀ i ∈ l, Disjoint A (S i)) :
    ∃ V, (l.map F).prod = outsideLift (siteSplit X A) V := by
  induction l with
  | nil =>
    refine ⟨1,?_⟩
    rw [List.map_nil,List.prod_nil,outsideLift,one_kronecker_one,submatrix_one_equiv]
  | cons i l ih =>
    obtain ⟨T,ht⟩ := supported_outside (hs i) (hd i List.mem_cons_self)
    obtain ⟨U,hu⟩ := ih fun j hj => hd j (List.mem_cons_of_mem _ hj)
    refine ⟨T * U,?_⟩
    rw [List.map_cons,List.prod_cons,ht,hu,outsideLift,outsideLift,outsideLift,
      submatrix_mul_equiv,← mul_kronecker_mul,one_mul]

end
end PolymerGas.Thermal
