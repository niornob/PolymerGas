import PolymerGas.Percolation.Tilt

namespace PolymerGas.Percolation

open scoped Classical
noncomputable section

theorem siteInfluence_relabel {I : Type} [Fintype I] [DecidableEq I]
    (w f : (I → Bool) → ℝ) (E : Equiv.Perm (I → Bool)) (i j : I)
    (hs : ∀ x, E x j = x i) (hw : ∀ x, w (E x) = w x)
    (hf : ∀ x, f (E x) = f x) :
    siteInfluence w f j = siteInfluence w f i := by
  have hat (e : Bool) (x : I → Bool) :
      atSite w j e (E x) = atSite w i e x := by
    simp [atSite, pinned, hw x, hs x]
  have hnum (e : Bool) :
      (∑ x, atSite w j e x * f x) = ∑ x, atSite w i e x * f x := by
    rw [← Equiv.sum_comp E (fun x => atSite w j e x * f x)]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hat e x, hf x]
  have hden (e : Bool) : (∑ x, atSite w j e x) = ∑ x, atSite w i e x := by
    rw [← Equiv.sum_comp E (fun x => atSite w j e x)]
    apply Finset.sum_congr rfl
    intro x hx
    exact hat e x
  simp only [siteInfluence, mean]
  rw [hnum true, hden true, hnum false, hden false]

end
end PolymerGas.Percolation
