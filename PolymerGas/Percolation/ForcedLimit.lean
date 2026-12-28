import PolymerGas.Percolation.Forced
import PolymerGas.Percolation.Leaf

/-! Forcing a bit deletes exactly its transition factor. The product identity
holds even for zero rounded mass. Cancellation uses the positive limiting
factor only after taking the limit of the ordinary leaf probabilities. -/
namespace PolymerGas.Percolation
open Filter Topology
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {w : (I → Bool) → ℝ}
  (hw : ∀ x, 0 < w x) (a : List I) (j : I) (b : List I) (z x : I → Bool)

def forcedLeaf (w : (I → Bool) → ℝ) (a : List I) (j : I) (b : List I)
    (z x : I → Bool) (r : ℕ) :=
  blockMean (fun u : I → Fin r → Bool => if forced w a j b z u (x j) = x then 1 else 0)

variable (hl : (a ++ j::b).Nodup) (hu : (a ++ j::b).toFinset = Finset.univ)

theorem forced_site {r : ℕ} (hb : j ∉ b) (u : I → Fin r → Bool) (e : Bool) :
    forced w a j b z u e j = e := by
  rw [forced, sample_fixed _ _ _ _ hb, Function.update_self]

include hw hl

theorem forced_factor (r : ℕ) :
    forcedLeaf w a j b z x r * bitMass (x j) (rounded r (nextBit w a.toFinset j x)) =
      leaf w r x (a ++ j::b) ∅ z := by
  obtain ⟨_,hjb,hdis⟩ := List.nodup_append'.mp hl
  have hb := (List.nodup_cons.mp hjb).1
  have ha : j ∉ a := fun h => hdis h (by simp)
  let q := nextBit w a.toFinset j x
  let hit (u : I → Fin r → Bool) : ℝ := if forced w a j b z u (x j) = x then 1 else 0
  have he (u : I → Fin r → Bool) (v : Fin r → Bool) :
      (if sample w r (Function.update u j v) (a ++ j::b) ∅ z = x then (1:ℝ) else 0) =
      hit u * (if draw r q v = x j then 1 else 0) := by
    rw [sample_redraw a j b z ha hb]
    let e := draw r (nextBit w a.toFinset j (sample w r u a ∅ z)) v
    change (if forced w a j b z u e = x then (1:ℝ) else 0) = _
    have heq : forced w a j b z u e = x → e = x j := fun h =>
      (forced_site a j b z hb u e (w := w)).symm.trans (congrFun h j)
    by_cases h : forced w a j b z u (x j) = x
    · have hp : nextBit w a.toFinset j (sample w r u a ∅ z) = q := by
        apply nextBit_congr
        intro i hi
        have hi' := List.mem_toFinset.mp hi
        have hn : i ∉ b := fun h' => hdis hi' (List.mem_cons_of_mem _ h')
        have hij : i ≠ j := fun hij => ha (hij ▸ hi')
        have hh := congrFun h i
        rw [forced, sample_fixed _ _ _ _ hn, Function.update_of_ne hij] at hh
        exact hh
      have hv : draw r q v = e := by unfold e; rw [hp]
      rw [hv, show hit u = 1 from if_pos h, one_mul]
      by_cases hx : e = x j
      · rw [hx, if_pos h, if_pos rfl]
      · rw [if_neg (mt heq hx), if_neg hx]
    · rw [show hit u = 0 from if_neg h, zero_mul]
      exact if_neg (fun ht => h (by rwa [← heq ht]))
  unfold leaf
  rw [redraw j]
  have hm (u : I → Fin r → Bool) :
      average (fun v => hit u * (if draw r q v = x j then 1 else 0)) =
        hit u * bitMass (x j) (rounded r q) := by
    rw [bitMass, ← draw_mass (nextBit_le_one hw a.toFinset j x) (r := r)]
    unfold average
    rw [← Finset.mul_sum, mul_left_comm]
  simp only [he, hm, forcedLeaf, blockMean, ← Finset.sum_mul, mul_assoc]
  rfl

include hu

theorem forcedLeaf_tendsto :
    Tendsto (forcedLeaf w a j b z x) atTop
      (𝓝 ((w x / ∑ y, w y) / bitMass (x j) (nextBit w a.toFinset j x))) := by
  have hp : bitMass (x j) (nextBit w a.toFinset j x) ≠ 0 := by
    intro he
    have hc := cylMass_step hw x a.toFinset j
    rw [he, mul_zero] at hc
    exact (pinned_total_pos hw (insert j a.toFinset) x).ne' hc
  have ht : Tendsto (fun r => bitMass (x j) (rounded r (nextBit w a.toFinset j x)))
      atTop (𝓝 (bitMass (x j) (nextBit w a.toFinset j x))) := by
    have h := rounded_tendsto _ (nextBit_nonneg hw a.toFinset j x)
    cases x j
    · exact tendsto_const_nhds.sub h
    · exact h
  apply (tendsto_mul_iff_of_ne_zero ht hp).mp
  simp only [forced_factor hw a j b z x hl, div_mul_cancel₀ _ hp]
  exact leaf_tendsto hw x _ z hl hu

def forcedMean (w f : (I → Bool) → ℝ) (s : Finset I) (j : I) (e : Bool) :=
  ∑ y, ((w y / ∑ t, w t) / bitMass (y j) (nextBit w s j y)) *
    (if y j = e then f y else 0)

theorem forced_mean_tendsto (f : (I → Bool) → ℝ) (e : Bool) :
    Tendsto (fun r => blockMean (fun u : I → Fin r → Bool => f (forced w a j b z u e)))
      atTop (𝓝 (forcedMean w f a.toFinset j e)) := by
  have hb := (List.nodup_cons.mp hl.of_append_right).1
  have he (r : ℕ) (u : I → Fin r → Bool) (y : I → Bool) :
      (if forced w a j b z u (y j) = y then (1:ℝ) else 0) * (if y j = e then f y else 0) =
      if forced w a j b z u e = y then f y else 0 := by
    by_cases h : y j = e
    · simp [h]
    · have hn : forced w a j b z u e ≠ y := fun ht =>
        h ((congrFun ht j).symm.trans (forced_site a j b z hb u e))
      rw [if_neg h, mul_zero, if_neg hn]
  have hm (r : ℕ) :
      blockMean (fun u : I → Fin r → Bool => f (forced w a j b z u e)) =
        ∑ y, forcedLeaf w a j b z y r * (if y j = e then f y else 0) := by
    simp only [forcedLeaf, blockMean, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, he]
    rw [Finset.sum_comm]
    simp
  simp only [hm, forcedMean]
  exact tendsto_finset_sum _ (fun y _ => (forcedLeaf_tendsto hw a j b z y hl hu).mul_const _)

theorem forced_gap_tendsto (f : (I → Bool) → ℝ) :
    Tendsto (fun r => blockMean (fun u : I → Fin r → Bool =>
      f (forced w a j b z u true) - f (forced w a j b z u false)))
      atTop (𝓝 (forcedMean w f a.toFinset j true - forcedMean w f a.toFinset j false)) := by
  simpa only [blockMean, Finset.sum_sub_distrib, mul_sub] using
    (forced_mean_tendsto hw a j b z hl hu f true).sub
      (forced_mean_tendsto hw a j b z hl hu f false)

end
end PolymerGas.Percolation
