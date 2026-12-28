import PolymerGas.Thermal.Avoid
import PolymerGas.Activity.Control
import PolymerGas.Cluster.Change

/-! The cost of deleting small witnesses and the dressed mass of large
witnesses both decay geometrically. Use 2k j < r to avoid any rounding. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Spacetime Cluster

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L]
    {X : Cellular (ZMod N)} {p : ℤ} (G : Grid X D L) (T : TimeBlocks M m)
    (d : Bool) (r : ℕ) (z : Spacetime.Col X (p+1) M → ℂ) {b : ℝ}

def keep (x : Small G T d p) : ℂ := if Witness G d r x.val then 0 else 1

theorem keep_norm (x : Small G T d p) : ‖keep G T d r x‖ ≤ 1 := by
  unfold keep
  split <;> simp

theorem keep_change :
    change (fun x : Small G T d p => z x.val) (keep G T d r) =
      fun x => avoid G d r z x.val := by
  funext x
  simp [change,keep,avoid,ite_mul]

variable (hg : Function.Injective (G.coord (p+1))) (hp : 0 < p+1+1)
    (j : ℕ) (hr : 2 * (p+1+1).toNat * j < r)

include hg hp hr in
theorem witness_index {x : Spacetime.Col X (p+1) M} (hw : Witness G d r x) :
    j < (roots G T d x).card :=
  lt_of_not_ge fun h => (hr.trans_le (witness_size G T d r hg hp x hw)).not_ge
    (Nat.mul_le_mul_left _ h)

variable [NeZero N]
include hg hp hr in
theorem small_cost (hc : Control G T d p z b) (hb : 0 < b) (ht : b ≤ threshold D) :
    changeCost (fun x : Small G T d p => z x.val) siteSize (keep G T d r) ≤
      volume D L m * ratio D b ^ j := by
  let S := Finset.univ.filter fun x : Small G T d p => Witness G d r x.val
  have he := total_mass supp (fun x : Small G T d p => z x.val) hc.1 hb ht S j
    (fun x hx => witness_index G T d r hg hp j hr (Finset.mem_filter.mp hx).2)
  refine le_trans (le_of_eq ?_) he
  unfold S
  rw [changeCost,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold keep siteSize
  split <;> simp

def LayerBound (p : ℤ) (z : Spacetime.Col X (p+1) M → ℂ) (b : ℝ) :=
  ∀ (S : Finset (Spacetime.Col X (p+1) M)),
    (∀ x ∈ S, (product X M).boundary p x = 0) →
    (∀ x ∈ S, (G.fineContact T d (p+1)).Connected x) →
    ∀ j : ℕ, (∀ x ∈ S, j < (roots G T d x).card) →
    (∑ x ∈ S, ‖z x‖ * Real.exp (2 * (roots G T d x).card)) ≤ volume D L m * ratio D b ^ j

include hg hp hr in
theorem large_cost (hc : LayerBound G T d p z b) :
    (∑ x ∈ (large G T d p).filter (Witness G d r), ‖z x‖ * Real.exp (roots G T d x).card) ≤
      volume D L m * ratio D b ^ j := by
  apply le_trans _ (hc ((large G T d p).filter (Witness G d r))
    (fun x hx => (large_iff.mp (Finset.mem_filter.mp hx).1).1)
    (fun x hx => (large_iff.mp (Finset.mem_filter.mp hx).1).2.2.1) j
    (fun x hx => witness_index G T d r hg hp j hr (Finset.mem_filter.mp hx).2))
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (norm_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (roots G T d x).card]

end
end PolymerGas.Thermal
