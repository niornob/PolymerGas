import PolymerGas.Cluster.AnyRoot
import PolymerGas.Cluster.Multiplier

/-! Mark one occurrence in the telescoping sum. The majorant is uniform
in its position, so summing over the n+1 positions removes one factorial. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ) (w : P → ℂ)

def changeCost (z : P → ℂ) (a : P → ℝ) (w : P → ℂ) :=
  ∑ x, ‖1 - w x‖ * (‖z x‖ * Real.exp (2 * a x))

variable (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) (hw : ∀ x, ‖w x‖ ≤ 1)

include hs hb hk in
private theorem mark_sum {n : ℕ} (r : Fin (n+1)) :
    (∑ u : Fin (n+1) → P, ‖1 - w (u r)‖ * ‖connectedWeight ζ z u‖) ≤
      (n.factorial : ℝ) * ∑ x, ‖1 - w x‖ * rootMajor ζ z a x n := by
  have maps : ∀ u ∈ (Finset.univ : Finset (Fin (n+1) → P)), u r ∈ Finset.univ :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (any_root ζ z a hs hb (kp_nonneg ζ z a hk) r x) (norm_nonneg _))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2])

include hs hb hk hw in
theorem delta_bound (n : ℕ) :
    delta ζ z w n ≤ ∑ x, ‖1 - w x‖ * rootMajor ζ z a x n := by
  let D := ∑ x, ‖1 - w x‖ * rootMajor ζ z a x n
  unfold delta
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun u _ => weight_change ζ z w hw u) (by positivity)).trans ?_
  rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun r _ => mark_sum ζ z a w hs hb hk r) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc ((n+1 : ℕ) : ℝ), ← Nat.cast_mul, ← Nat.factorial_succ]
  exact inv_mul_cancel_left₀ (by positivity) D

include hs hb hk hw in
theorem absolute_change :
    Summable (delta ζ z w) ∧ ∑' n, delta ζ z w n ≤ changeCost z a w := by
  have bound (s : Finset ℕ) : ∑ n ∈ s, delta ζ z w n ≤ changeCost z a w := by
    refine (Finset.sum_le_sum fun n _ => delta_bound ζ z a w hs hb hk hw n).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rootMajor_bound ζ z a hk x s) (norm_nonneg _)
  have h := summable_of_sum_le (f := delta ζ z w) (delta_nonneg ζ z w) bound
  exact ⟨h,h.tsum_le_of_sum_le bound⟩

include hs hb hk hw in
theorem log_delta :
    ‖clusterLog ζ (change z w) - clusterLog ζ z‖ ≤ ∑' n, delta ζ z w n := by
  have h := (kp_expansion ζ z a hs hb hk).2.1
  have h' := (kp_expansion ζ (change z w) a hs hb (kp_change ζ z a w hk hw)).2.1
  obtain ⟨hd,_⟩ := absolute_change ζ z a w hs hb hk hw
  have hsum : Summable (fun n => ‖logCoeff ζ (change z w) (n+1) - logCoeff ζ z (n+1)‖) :=
    hd.of_nonneg_of_le (fun _ => norm_nonneg _) (delta_coeff ζ z w)
  rw [clusterLog,clusterLog, ← h'.tsum_sub h, (h'.sub h).tsum_eq_zero_add]
  have hz (v : P → ℂ) : logCoeff ζ v 0 = 0 := by simp [logCoeff, connectedSum_zero]
  rw [hz, hz, sub_zero, zero_add]
  exact (norm_tsum_le_tsum_norm hsum).trans
    (hsum.tsum_le_tsum (delta_coeff ζ z w) hd)

include hs hb hk hw in
theorem quantum_change :
    ‖clusterLog ζ (change z w) - clusterLog ζ z‖ ≤ changeCost z a w :=
  (log_delta ζ z a w hs hb hk hw).trans (absolute_change ζ z a w hs hb hk hw).2

end
end PolymerGas.Cluster
