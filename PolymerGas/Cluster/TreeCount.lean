import PolymerGas.Cluster.TreeTotal
import PolymerGas.Cluster.TreeCoeff
import PolymerGas.Cluster.Normalize
import PolymerGas.Cluster.SubsetCount

/-! Uniform comparison over arbitrary finite position sets with designated roots. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V P : Type} [LinearOrder V] [Fintype V] [Fintype P]
  (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

def splitCost (K : P → P → ℝ) (x : P) (N k : ℕ) :=
  (k : ℝ) * (((k-1).factorial : ℝ) * limb K (k-1) x *
    (((N-k).factorial : ℝ) * treeCoeff K (N-k) x))

omit [Fintype V] [LinearOrder V] in
theorem splitCost_sum (K : P → P → ℝ) (x : P) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * splitCost K x (n+1) (j+1)) =
      ((n+1).factorial : ℝ) * treeCoeff K (n+1) x := by
  rw [treeCoeff_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [splitCost, Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
  exact normalize_count n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ _

private theorem compare_split {s b : Finset V} {r p : V} {n : ℕ} (x : P)
    (hr : r ∈ s) (hn : (s.erase r).card = n+1)
    (hb : b ⊆ s.erase r) (hp : p ∈ b)
    (ih : ∀ j < n+1, ∀ (c : Finset V) (w : V), w ∈ c → (c.erase w).card = j →
      ∀ y, total ζ z a c w y ≤ (j.factorial : ℝ) * treeCoeff (branch ζ z a) j y) :
    (∑ v ∈ b, (∑ y, branch ζ z a x y * total ζ z a b v y) * total ζ z a (s \ b) r x) ≤
      splitCost (branch ζ z a) x (n+1) b.card := by
  let K := branch ζ z a
  have hpos : 0 < b.card := Finset.card_pos.mpr ⟨p,hp⟩
  have hle : b.card ≤ n+1 := hn ▸ Finset.card_le_card hb
  have hr' : r ∈ s \ b := Finset.mem_sdiff.mpr ⟨hr,fun h => Finset.notMem_erase _ _ (hb h)⟩
  have hcard : ((s \ b).erase r).card = n+1-b.card := by
    rw [Finset.card_erase_of_mem hr',Finset.card_sdiff_of_subset (hb.trans (Finset.erase_subset _ _))]
    rw [Finset.card_erase_of_mem hr] at hn
    omega
  have hd := ih (n+1-b.card) (by omega) _ _ hr' hcard x
  rw [splitCost, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  refine mul_le_mul ?_ hd (total_nonneg _ _ _ _ _ _) ?_
  · rw [limb, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_left_comm ((_:ℕ).factorial : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (ih (b.card-1) (by omega) _ _ hv (Finset.card_erase_of_mem hv) y)
      (branch_nonneg _ _ _ _ _)
  · exact mul_nonneg (by positivity) (limb_nonneg K (branch_nonneg _ _ _) _ _)

theorem total_bound (hs : ∀ x y, ζ x y = ζ y x) (n : ℕ) (s : Finset V) (r : V)
    (hr : r ∈ s) (hn : (s.erase r).card = n) (x : P) :
    total ζ z a s r x ≤ (n.factorial : ℝ) * treeCoeff (branch ζ z a) n x := by
  induction n using Nat.strong_induction_on generalizing s r x with
  | h n ih =>
    cases n with
    | zero =>
      have he : s = {r} := by
        have h := Finset.insert_erase hr
        rw [Finset.card_eq_zero.mp hn] at h
        exact h.symm
      rw [he, total_single,treeCoeff]
      simp
    | succ n =>
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase r).card)
      refine (total_split ζ z a hs hr hp x).trans ?_
      calc
        _ ≤ ∑ b ∈ (s.erase r).powerset with p ∈ b,
            splitCost (branch ζ z a) x (n+1) b.card := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hb
          exact compare_split ζ z a x hr hn (Finset.mem_powerset.mp hb) hp ih
        _ = _ := by
          rw [marked_count _ _ hp (splitCost (branch ζ z a) x (n+1)), hn, Nat.add_sub_cancel]
          exact splitCost_sum _ _ _

theorem root_le_coeff (hs : ∀ x y, ζ x y = ζ y x) (n : ℕ) (x : P) :
    rootTerm ζ z a x n ≤ treeCoeff (branch ζ z a) n x := by
  rw [root_as_total]
  have h := total_bound ζ z a hs n Finset.univ (0 : Fin (n+1)) (Finset.mem_univ _)
    (by simp) x
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

end
end PolymerGas.Cluster
