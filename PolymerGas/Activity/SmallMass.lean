import PolymerGas.Activity.LocalChain
import PolymerGas.Activity.Layer

/-! The cluster labels are the small closed polymers themselves. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {p : ℤ} {t u : ZMod M → ℝ} {β ε Jmin s : ℝ}
    (G : Grid X D L) (d : Bool) (J : X.cell (p+1) → ℝ)
    (w : X.cell (p+1+1) → ZMod M → ZMod N → ℂ)

theorem small_mass (hg : ∀ q, Function.Bijective (G.coord q)) (hreg : Extended N D P ε Jmin β s)
    (hk : (p+1+1).toNat ≤ max P (D-P))
    (ht : Durations m t β (duration ε Jmin)) (hu : Durations m u β (duration ε Jmin))
    (hJ : ∀ a, Jmin ≤ J a) (hw : ∀ c, SliceBound t s (w c)) :
    RootBound (fun x : Small G (TimeBlocks.balanced M m ht.blocks) d p => supp x)
      (fun x => fineWeight w d u J x.val) D (N*ε) := by
  intro S a n hn h
  let f := fun x : Small G (TimeBlocks.balanced M m ht.blocks) d p => x.val
  have hi : Function.Injective f := Subtype.val_injective
  have hc : ∀ x ∈ S.image f, (product X M).boundary p x = 0 := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property.1
  have hconn : ∀ x ∈ S.image f, (G.fineContact (TimeBlocks.balanced M m ht.blocks) d
      (p+1)).Connected x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property.2.2.1
  have hb := rooted_activity G d J w hg hreg hk ht hu hJ hw (S.image f) hc hconn a n hn
    (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact h y hy)
  rw [Finset.sum_image hi.injOn] at hb
  exact hb

end
end PolymerGas.Activity
