import PolymerGas.Percolation.Fresh
import PolymerGas.Percolation.Path

/-! Exact leaf probabilities of the block sampler, including zero-mass
leaves. Only the true weight function is required to be positive. -/
namespace PolymerGas.Percolation
open Filter Topology
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {w : (I → Bool) → ℝ} (hw : ∀ x, 0 < w x)
  (r : ℕ) (x : I → Bool)

def leaf (w : (I → Bool) → ℝ) (r : ℕ) (x : I → Bool)
    (l : List I) (s : Finset I) (z : I → Bool) :=
  blockMean (fun u => if sample w r u l s z = x then 1 else 0)

include hw

theorem leaf_step (j : I) (l : List I) (s : Finset I) (z : I → Bool)
    (hj : j ∉ l) (hs : ∀ i ∈ s, z i = x i) :
    leaf w r x (j::l) s z =
      bitMass (x j) (rounded r (nextBit w s j x)) *
        leaf w r x l (insert j s) (Function.update z j (x j)) := by
  let q := nextBit w s j x
  let rest (u : I → Fin r → Bool) :=
    sample w r u l (insert j s) (Function.update z j (x j))
  have he (u : I → Fin r → Bool) (b : Fin r → Bool) :
      (if sample w r (Function.update u j b) (j::l) s z = x then (1:ℝ) else 0) =
      (if draw r q b = x j then 1 else 0) * (if rest u = x then 1 else 0) := by
    rw [sample, Function.update_self, nextBit_congr s j hs, sample_update _ _ _ _ _ hj]
    by_cases h : draw r q b = x j
    · simp only [show nextBit w s j x = q from rfl, h, if_true, one_mul, rest]
    · rw [if_neg h, zero_mul]
      apply if_neg
      intro hc
      have ht := congrFun hc j
      rw [sample_fixed _ _ _ _ hj, Function.update_self] at ht
      exact h ht
  unfold leaf
  rw [redraw j]
  have hm (u : I → Fin r → Bool) :
      average (fun b => (if draw r q b = x j then (1:ℝ) else 0) *
          (if rest u = x then 1 else 0)) =
        bitMass (x j) (rounded r q) * (if rest u = x then 1 else 0) := by
    rw [bitMass, ← draw_mass (nextBit_le_one hw s j x) (r := r)]
    unfold average
    rw [← Finset.sum_mul, mul_assoc]
  simp only [he, hm, blockMean, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem leaf_path (l : List I) (s : Finset I) (z : I → Bool) (hl : l.Nodup)
    (hs : ∀ i ∈ s, z i = x i) (hz : ∀ i ∉ l, z i = x i) :
    leaf w r x l s z = path w (rounded r) x l s := by
  induction l generalizing s z with
  | nil =>
    have h : z = x := funext fun i => hz i (by simp)
    simp only [leaf, sample, h, if_true, blockMean_const, path]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [leaf_step hw r x j l s z hl.1 hs, path]
    refine congrArg (_ * ·) (ih _ _ hl.2 ?_ ?_)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Function.update_self ..
      · by_cases h : i = j
        · subst i; exact Function.update_self ..
        · rw [Function.update_of_ne h, hs i hi]
    · intro i hi
      by_cases h : i = j
      · subst i; exact Function.update_self ..
      · rw [Function.update_of_ne h, hz i (by simp [h,hi])]

theorem leaf_tendsto (l : List I) (z : I → Bool) (hl : l.Nodup) (hu : l.toFinset = Finset.univ) :
    Tendsto (fun k => leaf w k x l ∅ z) atTop (𝓝 (w x / ∑ y, w y)) := by
  have he (k : ℕ) := leaf_path hw k x l ∅ z hl (by simp) (by
    intro i hi
    exact (hi (List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ i))).elim)
  simp only [he, ← path_law hw x l hu]
  exact path_tendsto hw x l ∅

theorem sample_mean_tendsto (l : List I) (z : I → Bool) (hl : l.Nodup)
    (hu : l.toFinset = Finset.univ) (f : (I → Bool) → ℝ) :
    Tendsto (fun k => blockMean (fun u => f (sample w k u l ∅ z))) atTop (𝓝 (mean w f)) := by
  have he (k : ℕ) : blockMean (fun u => f (sample w k u l ∅ z)) =
      ∑ y, leaf w k y l ∅ z * f y := by
    simp only [leaf, blockMean, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  have hm : mean w f = ∑ y, (w y / ∑ a, w a) * f y := by
    simp only [mean, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [he, hm]
  exact tendsto_finset_sum _ (fun y _ => (leaf_tendsto hw y l z hl hu).mul_const (f y))

end
end PolymerGas.Percolation
