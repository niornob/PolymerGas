import PolymerGas.Activity.Total
import PolymerGas.Activity.Rooted
import Mathlib.Analysis.SpecificLimits.Normed

/-! Large components. The unused second exponential in the total root
estimate pays for a direct exp(−L/8) bound, uniform in the fine mesh. -/

namespace PolymerGas.Activity
open Cubical Spacetime Filter
open scoped Classical Topology
noncomputable section

def largeCost (D m L : ℕ) := volume D L m * Real.exp (-(L:ℝ)/8)

theorem largeCost_zero (D m : ℕ) : Tendsto (largeCost D m) atTop (𝓝 0) := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one D
    (Real.exp_pos (-(1:ℝ)/8)).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc := hh.const_mul ((2:ℝ)^D * m)
  rw [mul_zero] at hc
  refine hc.congr fun L => ?_
  unfold largeCost volume
  rw [← Real.exp_nat_mul,show (L:ℝ)*(-1/8) = -(L:ℝ)/8 by ring]
  ring

variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {p : ℤ} {t u : ZMod M → ℝ} {β ε Jmin s : ℝ}
    (G : Grid X D L) (d : Bool) (J : X.cell (p+1) → ℝ)
    (w : X.cell (p+1+1) → ZMod M → ZMod N → ℂ)
    (hg : ∀ q, Function.Bijective (G.coord q)) (hreg : Extended N D P ε Jmin β s)
    (hk : (p+1+1).toNat ≤ max P (D-P))
    (ht : Durations m t β (duration ε Jmin)) (hu : Durations m u β (duration ε Jmin))
    (hJ : ∀ a, Jmin ≤ J a) (hw : ∀ c, SliceBound t s (w c))

include hg hreg hk ht hu hJ hw

theorem large_root_sum (S : Finset (Spacetime.Col X (p+1) M))
    (hc : ∀ x ∈ S, (product X M).boundary p x = 0)
    (hconn : ∀ x ∈ S, (G.fineContact (TimeBlocks.balanced M m ht.blocks) d (p+1)).Connected x)
    (hl : ∀ x ∈ S, L ≤ 8 * (occupied G ht.blocks d x).card) :
    (∑ x ∈ S, ‖fineWeight w d u J x‖ * Real.exp (occupied G ht.blocks d x).card) ≤
      largeCost D m L := by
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
  have hm := total_mass U z hr hreg.small.1 hreg.small.2 S.attach 0 (by
    intro i _
    have h : L ≤ 8 * (U i).card := hl i.val i.property
    have := NeZero.pos L
    omega)
  rw [pow_zero,mul_one] at hm
  rw [← Finset.sum_attach S (fun x => ‖fineWeight w d u J x‖ *
    Real.exp (occupied G ht.blocks d x).card)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (Real.exp_pos (-(L:ℝ)/8)).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : (L:ℝ) ≤ 8 * ((U i).card:ℝ) := by exact_mod_cast hl i.val i.property
  apply Real.exp_le_exp.mpr
  change ((U i).card:ℝ) ≤ _
  linarith

end
end PolymerGas.Activity
