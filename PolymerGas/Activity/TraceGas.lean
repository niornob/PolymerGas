import PolymerGas.Activity.Regroup
import PolymerGas.Activity.AllWeights

/-! Relate the normalized gas at zero background to the actual transfer
matrix trace. The product differential acts on both spatial and time cells. -/

namespace PolymerGas.Activity
open Spacetime Gas Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (τ : ℂ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)

theorem trace_partition :
    Matrix.trace ((transfer X p τ J K g f) ^ M) =
      partition ((product X M).d p) (Trace.W X p M τ K g) (Trace.V X p M τ J f) 0 0 := by
  let w := fun φ : Col X p M => (∏ c, Trace.W X p M τ K g c (D X p M φ c)) *
    ∏ i, Trace.V X p M τ J f i (φ i)
  calc
    _ = ∑ φ : Col X p M, w φ := by
      rw [Trace.slices,← (Spacetime.assemble X p M).sum_comp,Fintype.sum_prod_type]
      exact total_congr fun s => total_congr fun n => (Trace.weight_assemble X p M τ J K g f s n).symm
    _ = _ := by
      unfold partition
      refine total_congr fun φ => ?_
      simp only [w,dotProduct_zero,AddChar.map_zero_eq_one,one_mul,add_zero,product_d]
      rfl

theorem partition_nonzero_of_normalized (i : ℤ)
    (w : Cell X (i+1+1) M → ZMod N → ℂ) (v : Cell X (i+1) M → ZMod N → ℂ)
    (hn : normalized (productDual X M) i 0 0 w v ≠ 0) :
    partition ((product X M).d (i+1)) w v 0 0 ≠ 0 := by
  intro hz
  apply hn
  rw [normalized,map_zero,hz,zero_div]

end
end PolymerGas.Activity
