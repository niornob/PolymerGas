import PolymerGas.Gauge.Selection
import PolymerGas.Gauge.FixedLimit

/-! Limit of the adaptive pair. The fallback uses two disjoint fixed slices,
so its contribution vanishes even though it can change the finite mean. -/
namespace PolymerGas.Gauge
open Cubical Filter Topology
open scoped Classical
noncomputable section

def halfway (n : ℕ) : ZMod (n+3) := ↑((n+3)/2 : ℕ)

theorem halfway_val (n : ℕ) : (halfway n).val = (n+3)/2 :=
  ZMod.val_natCast_of_lt (by omega)

theorem halfway_ne (n : ℕ) : halfway n ≠ 0 := by
  intro h
  have he := halfway_val n
  rw [h,ZMod.val_zero] at he
  omega

abbrev sliceTorus (N p n : ℕ) := torus (ZMod N) (2*(p+1)+1) (n+3)
abbrev SliceClass (N p n : ℕ) := ((sliceTorus N p n).presentation p).H

variable {N : ℕ} [Fact N.Prime] (p : ℕ)
    (α : ∀ n, SliceClass N p n) (ha : ∀ n, α n ≠ 0)
    (o : ∀ n, Listing (PairOf p (α n)))
    (t : ℝ) (ht : 0 ≤ t)

def success (n : ℕ) := slabProb p (halfway n) (α n) t
def correlation (n : ℕ) := selectedProb p (halfway n) (α n) (o n) t
def fallback (n : ℕ) := fallbackProb p (halfway n) (α n) (o n) t

include ha ht in
theorem fallback_limit : Tendsto (fallback p α o t) atTop (𝓝 0) := by
  let u := fun n => embedSlice p (0 : ZMod (n+3)) (o n).head.1.val.val
  let v := fun n => embedSlice p (halfway n) (o n).head.2.val.val
  exact fixed_limit (N := N) p t ht u v
    (fun n => representative_winds (0 : ZMod (n+3)) p (α n) (ha n) (o n).head.1)
    (fun n => representative_winds (halfway n) p (α n) (ha n) (o n).head.2)
    (fun n => slices_disjoint (halfway n) p (halfway_ne n)
      (o n).head.1.val.val (o n).head.2.val.val)

include ha ht in
theorem success_bounds (n : ℕ) :
    ontoProb t (middle N p n) p ≤ success p α t n ∧
    success p α t n ≤ nonzeroProb t (middle N p n) p := by
  have hw := open_nonneg t (middle N p n) p ht
  exact ⟨event_le hw (fun y => (slab_sandwich p _ (halfway_ne n) _ y (ha n)).1),
    event_le hw (fun y => (slab_sandwich p _ (halfway_ne n) _ y (ha n)).2)⟩

theorem correlation_gap (n : ℕ) (h : 0 ≤ t) :
    success p α t n ≤ correlation p α o t n ∧
    correlation p α o t n ≤ success p α t n + fallback p α o t n ∧
    correlation p α o t n ≤ 1 :=
  selected_bounds p (halfway n) (α n) (o n) t h

variable (ds : MiddleInput N p) (ho : Odd N) (β k : ℝ) (hβ : 0 < β) (hk : 0 < k)
include ha ds ho hβ hk

theorem adaptive_below (h : β*k < threshold N) :
    Tendsto (success p α (β*k)) atTop (𝓝 0) ∧
    Tendsto (correlation p α o (β*k)) atTop (𝓝 0) := by
  have ht' := (mul_pos hβ hk).le
  have hs : Tendsto (success p α (β*k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (middle_below N p ds ho β k hβ hk h)
      (fun _ => event_nonneg (open_nonneg _ _ _ ht') _)
      (fun n => (success_bounds p α ha _ ht' n).2)
  have he := hs.add (fallback_limit p α ha o _ ht')
  rw [zero_add] at he
  exact ⟨hs,tendsto_of_tendsto_of_tendsto_of_le_of_le hs he
    (fun n => (correlation_gap p α o _ n ht').1)
    (fun n => (correlation_gap p α o _ n ht').2.1)⟩

theorem adaptive_above (h : threshold N < β*k) :
    Tendsto (success p α (β*k)) atTop (𝓝 1) ∧
    Tendsto (correlation p α o (β*k)) atTop (𝓝 1) := by
  have ht' := (mul_pos hβ hk).le
  have hs : Tendsto (success p α (β*k)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (middle_above N p ds ho β k hβ hk h)
      tendsto_const_nhds (fun n => (success_bounds p α ha _ ht' n).1)
      (fun n => (correlation_gap p α o _ n ht').1.trans (correlation_gap p α o _ n ht').2.2)
  exact ⟨hs,tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
    (fun n => (correlation_gap p α o _ n ht').1)
    (fun n => (correlation_gap p α o _ n ht').2.2)⟩

end
end PolymerGas.Gauge
