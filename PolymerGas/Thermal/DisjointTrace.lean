import PolymerGas.Thermal.SeparatedProduct
import PolymerGas.Thermal.SplitTrace
import PolymerGas.Thermal.SiteProduct

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {α : Type}
    (P : ∀ i, Matrix (X i) (X i) ℂ)
    (F : α → Matrix (∀ i, X i) (∀ i, X i) ℂ) (S : α → Finset I)

/-- Factor out one supported observable from a product over the remaining
sites. No choice of order or commutation hypothesis is needed. -/
theorem disjoint_trace (hp : ∀ i, Density (P i)) (hs : ∀ i, Supported (S i) (F i))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (l : List α) (hl : l.Nodup) :
    trace ((l.map F).prod * siteProduct P) =
      (l.map fun i => trace (F i * siteProduct P)).prod := by
  induction l with
  | nil => simpa using siteProduct_trace P hp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have h : ∀ j ∈ l, Disjoint (S i) (S j) := fun j hj =>
      hd i j (fun he => hi (he.symm ▸ hj))
    obtain ⟨U,hu⟩ := outside_product F S (S i) l hs h
    obtain ⟨T,ht⟩ := hs i
    obtain ⟨A,B,he⟩ := siteProduct_split P (S i)
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← ih hl,ht,hu]
    have ht' := split_pair_trace (siteSplit X (S i)) T A U B he (siteProduct_trace P hp)
    exact ht'

end
end PolymerGas.Thermal
