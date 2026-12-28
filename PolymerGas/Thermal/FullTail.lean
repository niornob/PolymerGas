import PolymerGas.Thermal.MixedCosts
import PolymerGas.Thermal.ProjectedRatio

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Cluster Spacetime

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {p q : ℤ} (h : p+1+1+(q+1)+1 = D) (T : TimeBlocks M m) (r : ℕ)
    (z : Spacetime.Col (torus (ZMod N) D L) (p+1) M → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M → ℂ)

local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D)
    (he : Control (primalGrid (ZMod N) D L) T false p z b)
    (hm : Control (orientedGrid (ZMod N) D L) T true q v b)
    (leE : LayerBound (primalGrid (ZMod N) D L) T false p z b)
    (leM : LayerBound (orientedGrid (ZMod N) D L) T true q v b)
    (hp : 1 < p+1+1) (hq : 1 < q+1+1) (j : ℕ)
    (hr : 2 * (p+1+1).toNat * j < r) (hr' : 2 * (q+1+1).toNat * j < r)

include hb ht he hm leE leM hp hq hr hr'
theorem full_tail (hl : 2 * largeCost D m L ≤ Real.log (3/2))
    (hprob : ((fullGas h z v T - fullGas h (avoid (G) false r z)
      (avoid (H) true r v) T) / fullGas h z v T).re ≤ 1) :
    ((fullGas h z v T - fullGas h (avoid (G) false r z)
      (avoid (H) true r v) T) / fullGas h z v T).re ≤ 18 * volume D L m * ratio D b ^ j := by
  let x := fun i : Electric T N D L p => z i.val
  let y := fun i : Magnetic T N D L q => v i.val
  have hk := rooted_kp h hp hq x y hb ht he.1 hm.1
  have hc : 0 ≤ 2 * (volume D L m * ratio D b ^ j) := by
    have := (ratio_bound D hb ht).1
    unfold volume
    positivity
  rw [full_projection h hp hq z v T,full_projection h hp hq _ _ T,
    mask_weights] at hprob ⊢
  refine le_trans (projected_tail (pairKernel h hp T N L) (smallWeights z v T)
    (Sum.elim siteSize siteSize) (tests T N D L p q) (fun i => ‖Sum.elim z v i‖) (testSize T)
    (amplitude h z v T) (amplitude h (avoid (G) false r z) (avoid (H) true r v) T)
    (familyMultiplier h hp hq) (smallMask T r) (isMarked r)
    (mixed_symm _ _ _ separated_symm separated_symm)
    (mixed_bound _ _ _ (fun i l => (pairPhase_norm h hp i l).le)) hk
    (family_norm h hp hq) (mask_norm T r) (fun _ => norm_nonneg _)
    (amplitude_le h z v T) (mask_amplitude h T r z v)
    (marked_change h hp hq x y hb ht he.1 hm.1) hc
    (deletion_cost T r z v hb ht he hm hp hq j hr hr') (amplitude_empty h z v T)
    (fun _ => Finset.prod_empty) (marked_cost T r z v leE leM hp hq j hr hr')
    ((combined_cost T z v he hm).trans hl) hprob) ?_
  exact le_of_eq (by ring)

end
end PolymerGas.Thermal
