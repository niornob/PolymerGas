import PolymerGas.Thermal.RefinedWeights
import PolymerGas.Thermal.Avoid

/-! The second exponential tilt and the geometric decay in retained size
hold for arbitrary subsets of the connected chains, including winding chains. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Spacetime

variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {p : ℤ} {t u : ZMod M → ℝ} {β ε Jmin s : ℝ}
    (G : Grid X D L) (d : Bool) (J : X.cell (p+1) → ℝ)
    (w : X.cell (p+1+1) → ZMod M → ZMod N → ℂ)
    (hg : ∀ q, Function.Bijective (G.coord q)) (hreg : Extended N D P ε Jmin β s)
    (hk : (p+1+1).toNat ≤ max P (D-P))
    (ht : Durations m t β (duration ε Jmin)) (hu : Durations m u β (duration ε Jmin))
    (hJ : ∀ a, Jmin ≤ J a) (hw : ∀ c, SliceBound t s (w c))

include hg hreg hk ht hu hJ hw

theorem fine_layers (S : Finset (Spacetime.Col X (p+1) M))
    (hc : ∀ x ∈ S, (product X M).boundary p x = 0)
    (hconn : ∀ x ∈ S, (G.fineContact (TimeBlocks.balanced M m ht.blocks) d (p+1)).Connected x)
    (j : ℕ) (hl : ∀ x ∈ S, j < (occupied G ht.blocks d x).card) :
    (∑ x ∈ S, ‖fineWeight w d u J x‖ * Real.exp (2 * (occupied G ht.blocks d x).card)) ≤
      volume D L m * ratio D (N*ε) ^ j := by
  let U := fun x : ↥S => occupied G ht.blocks d x.val
  let z := fun x : ↥S => fineWeight w d u J x.val
  have hr : RootBound U z D (N*ε) := by
    intro V a n hn h
    have sub : V.image Subtype.val ⊆ S := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact x.property
    have he := rooted_activity G d J w hg hreg hk ht hu hJ hw (V.image Subtype.val)
      (fun x hx => hc x (sub hx)) (fun x hx => hconn x (sub hx)) a n hn (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        exact h y hy)
    rw [Finset.sum_image Subtype.val_injective.injOn] at he
    exact he
  have hm := total_mass U z hr hreg.small.1 hreg.small.2 S.attach j
    (fun i _ => hl i.val i.property)
  rw [← Finset.sum_attach S (fun x => ‖fineWeight w d u J x‖ *
    Real.exp (2 * (occupied G ht.blocks d x).card))]
  exact hm

end
end PolymerGas.Thermal
