import PolymerGas.Thermal.MixedMasks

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

include hb ht he hm hp hq hr hr' in
theorem deletion_cost :
    changeCost (smallWeights z v T) (Sum.elim siteSize siteSize) (smallMask T r) ≤
      2 * (volume D L m * ratio D b ^ j) := by
  rw [changeCost,Fintype.sum_sum_type,two_mul]
  exact add_le_add (small_cost (G) T false r z Function.injective_id (by omega) j hr he hb ht)
    (small_cost (H) T true r v (gridCell (ZMod N) D L _).symm.injective (by omega) j hr' hm hb ht)

include hp hq leE leM hr hr' in
theorem marked_cost :
    (∑ i ∈ (tests T N D L p q).filter (isMarked r), dressed (fun i => ‖Sum.elim z v i‖)
      (testSize T) i) ≤ 2 * (volume D L m * ratio D b ^ j) := by
  have he := large_cost (G) T false r z Function.injective_id (by omega) j hr leE
  have hm := large_cost (H) T true r v (gridCell (ZMod N) D L _).symm.injective (by omega) j hr' leM
  rw [Finset.sum_filter] at he hm
  rw [Finset.sum_filter,tests,Finset.sum_disjSum,two_mul]
  exact add_le_add he hm

include he hm in
theorem combined_cost :
    (∑ i ∈ tests T N D L p q, dressed (fun i => ‖Sum.elim z v i‖) (testSize T) i) ≤
        2 * largeCost D m L := by
  rw [tests,Finset.sum_disjSum,two_mul]
  exact add_le_add he.2 hm.2

end
end PolymerGas.Thermal
