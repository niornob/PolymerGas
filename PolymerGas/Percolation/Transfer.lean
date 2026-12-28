import PolymerGas.Percolation.Blocks

/-! A sharp-threshold estimate on the finite dependent cube. Fix the cube
and degree cutoff first, then let the coding precision tend to infinity. -/
namespace PolymerGas.Percolation
open Filter Topology
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem dependent_influence_bound {w f : (I → Bool) → ℝ} (hw : ∀ x, 0 < w x)
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hm : Monotone f)
    (n : ℕ) (M : ℝ) (hM : ∀ i, siteInfluence w f i ≤ M) :
    4 * mean w f * (1 - mean w f) ≤
      2 * (∑ i, siteInfluence w f i) / ((n:ℝ)+1) +
        3^n * (2 * ∑ i, siteInfluence w f i) * Real.sqrt M := by
  let l := (Finset.univ : Finset I).toList
  have hd : l.Nodup := Finset.nodup_toList _
  have hu : l.toFinset = Finset.univ := Finset.toList_toFinset _
  have split (i : I) : ∃ a b, l = a ++ i::b :=
    List.append_of_mem (by simp [l])
  choose a b hab using split
  have hd' (i) : (a i ++ i::b i).Nodup := hab i ▸ hd
  have hu' (i) : (a i ++ i::b i).toFinset = Finset.univ := hab i ▸ hu
  have hf' : 0 ≤ f := by
    intro x
    rcases hf x with h | h <;> simp [h]
  let z : I → Bool := fun _ => false
  let g (r : ℕ) (u : I → Fin r → Bool) := f (sample w r u l ∅ z)
  let d (r : ℕ) (i : I) := blockMean (fun u : I → Fin r → Bool =>
    f (forced w (a i) i (b i) z u true) - f (forced w (a i) i (b i) z u false))
  let D (i : I) := forcedMean w f (a i).toFinset i true - forcedMean w f (a i).toFinset i false
  have hD (i) : 0 ≤ D i ∧ D i ≤ siteInfluence w f i :=
    forced_gap_le hw hl hf' hm (a i) i (b i) (hd' i) (hu' i)
  let err (r : ℕ) := ∑ i, |d r i - D i|
  have he : Tendsto err atTop (𝓝 0) := by
    have ht (i) : Tendsto (fun r => |d r i - D i|) atTop (𝓝 0) := by
      have h : Tendsto (fun r => d r i) atTop (𝓝 (D i)) :=
        forced_gap_tendsto hw (a i) i (b i) z (hd' i) (hu' i) f
      simpa only [sub_self, abs_zero] using (h.sub_const (D i)).abs
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => ht i)
  let J (r : ℕ) (i : I) := siteInfluence w f i + err r
  have hJ (r : ℕ) : 0 ≤ J r := fun i =>
    add_nonneg ((hD i).1.trans (hD i).2) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hb (r : ℕ) (i : I) (k : Fin r) :
      blockMean (fun u => |g r u - g r (changeBlock i k u)|) ≤
        ((2 * 2^k.val : ℕ) : ℝ) / (2:ℝ)^r * J r i := by
    have ha : i ∉ a i := fun h => (hd' i).disjoint h (by simp)
    have hbi := (List.nodup_cons.mp (hd' i).of_append_right).1
    unfold g
    rw [hab i]
    apply (sample_flip_bound hw hl (a i) i (b i) z ha hbi hm k).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h : |d r i - D i| ≤ err r :=
      Finset.single_le_sum (f := fun t => |d r t - D t|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    change d r i ≤ siteInfluence w f i + err r
    linarith [(hD i).2, le_abs_self (d r i - D i)]
  have ht : Tendsto (fun r => ∑ i, J r i) atTop (𝓝 (∑ i, siteInfluence w f i)) := by
    apply tendsto_finset_sum
    intro i _
    simpa only [add_zero] using he.const_add (siteInfluence w f i)
  have hv : Tendsto (fun r => blockMean (g r)) atTop (𝓝 (mean w f)) :=
    sample_mean_tendsto hw l z hd hu f
  have hmax : Tendsto (fun r => M + err r) atTop (𝓝 M) := by
    simpa only [add_zero] using he.const_add M
  have ht' := ht.const_mul 2
  apply le_of_tendsto_of_tendsto' (((hv.const_mul 4).mul (tendsto_const_nhds.sub hv)))
    ((ht'.div_const ((n:ℝ)+1)).add ((ht'.const_mul (3^n)).mul hmax.sqrt))
  intro r
  exact block_variance (g r) (fun u => hf _) (J r) (hJ r) (M + err r)
    (fun i => add_le_add (hM i) le_rfl) (hb r) n

end
end PolymerGas.Percolation
