import PolymerGas.Percolation.ForcedLimit

/-! Compare the forced law directly on the original cube. On the true slice
the reciprocal transition factor decreases, and on the false slice it increases. -/
namespace PolymerGas.Percolation
open Filter Topology
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {w f : (I → Bool) → ℝ} (hw : ∀ x, 0 < w x)
  (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
  (hf : 0 ≤ f) (hm : Monotone f)

def atSite (w : (I → Bool) → ℝ) (j : I) (e : Bool) :=
  pinned w {j} (fun _ => e)

def siteInfluence (w f : (I → Bool) → ℝ) (j : I) :=
  mean (atSite w j true) f - mean (atSite w j false) f

def tilt (w : (I → Bool) → ℝ) (s : Finset I) (j : I) (e : Bool) (y : I → Bool) :=
  (atSite w j e y / ∑ t, w t) / bitMass (y j) (nextBit w s j y)

theorem forced_sum (s : Finset I) (j : I) (e : Bool) :
    forcedMean w f s j e = ∑ y, tilt w s j e y * f y := by
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y j = e <;> simp [tilt, atSite, pinned, h]

include hw

theorem actual_mass_pos (s : Finset I) (j : I) (y : I → Bool) :
    0 < bitMass (y j) (nextBit w s j y) := by
  have hp : 0 < cylMass w s y := pinned_total_pos hw s y
  have h : 0 < cylMass w (insert j s) y := pinned_total_pos hw _ _
  rw [cylMass_step hw] at h
  exact pos_of_mul_pos_right h hp.le

theorem tilt_nonneg (s : Finset I) (j : I) (e : Bool) : 0 ≤ tilt w s j e :=
  fun y => div_nonneg (div_nonneg (pinned_nonneg hw _ _ _) (total_pos hw).le)
    (actual_mass_pos hw s j y).le

variable (a : List I) (j : I) (b : List I)
    (hd : (a ++ j::b).Nodup) (hu : (a ++ j::b).toFinset = Finset.univ)

include hd hu in
theorem tilt_total (e : Bool) : ∑ y, tilt w a.toFinset j e y = 1 := by
  have h := forced_mean_tendsto hw a j b (fun _ => false) hd hu (fun _ => 1) e
  simp only [blockMean_const, forced_sum, mul_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

include hl

theorem tilt_true_cross (s : Finset I) (x y : I → Bool) :
    tilt w s j true x * atSite w j true y ≤
      tilt w s j true (x ⊓ y) * atSite w j true (x ⊔ y) := by
  have h : atSite w j true x * atSite w j true y ≤
      atSite w j true (x ⊓ y) * atSite w j true (x ⊔ y) :=
    pinned_cross hw hl {j} (z := fun _ => true) le_rfl x y
  have hp : 0 ≤ atSite w j true := pinned_nonneg hw _ _
  by_cases he : x j = true ∧ y j = true
  · unfold tilt
    simp only [div_mul_eq_mul_div]
    refine div_le_div₀ (div_nonneg (mul_nonneg (hp _) (hp _)) (total_pos hw).le)
      (div_le_div_of_nonneg_right h (total_pos hw).le) (actual_mass_pos hw _ _ _) ?_
    simp only [bitMass, Pi.inf_apply, he.1, he.2, inf_idem, if_true]
    exact nextBit_mono hw s j hl inf_le_left
  · have hz : atSite w j true x * atSite w j true y = 0 := by
      by_cases hx : x j = true
      · simp [atSite, pinned, show y j ≠ true from fun hy => he ⟨hx,hy⟩]
      · simp [atSite, pinned, hx]
    have h0 := mul_nonneg (tilt_nonneg hw s j true (x ⊓ y)) (hp (x ⊔ y))
    unfold tilt at *
    simpa only [div_mul_eq_mul_div, hz, zero_div] using h0

theorem tilt_false_cross (s : Finset I) (x y : I → Bool) :
    atSite w j false x * tilt w s j false y ≤
      atSite w j false (x ⊓ y) * tilt w s j false (x ⊔ y) := by
  have h : atSite w j false x * atSite w j false y ≤
      atSite w j false (x ⊓ y) * atSite w j false (x ⊔ y) :=
    pinned_cross hw hl {j} (z := fun _ => false) le_rfl x y
  have hp : 0 ≤ atSite w j false := pinned_nonneg hw _ _
  by_cases he : x j = false ∧ y j = false
  · unfold tilt
    simp only [← mul_div_assoc]
    refine div_le_div₀ (div_nonneg (mul_nonneg (hp _) (hp _)) (total_pos hw).le)
      (div_le_div_of_nonneg_right h (total_pos hw).le) (actual_mass_pos hw _ _ _) ?_
    simp only [bitMass, Pi.sup_apply, he.1, he.2, sup_idem, Bool.false_eq_true, if_false]
    exact sub_le_sub_left (nextBit_mono hw s j hl le_sup_right) _
  · have hz : atSite w j false x * atSite w j false y = 0 := by
      by_cases hx : x j = false
      · simp [atSite, pinned, show y j ≠ false from fun hy => he ⟨hx,hy⟩]
      · simp [atSite, pinned, hx]
    have h0 := mul_nonneg (hp (x ⊓ y)) (tilt_nonneg hw s j false (x ⊔ y))
    unfold tilt at *
    simpa only [← mul_div_assoc, hz, zero_div] using h0

omit hw hl in
theorem compare_supported {u v : (I → Bool) → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : 0 < ∑ x, u x) (hV : 0 < ∑ x, v x)
    (h : ∀ x y, u x * v y ≤ u (x ⊓ y) * v (x ⊔ y))
    (hf' : 0 ≤ f) (hm' : Monotone f) : mean u f ≤ mean v f := by
  unfold mean
  rw [div_le_div_iff₀ hU hV, mul_comm (∑ i, v i * f i)]
  apply four_functions_theorem_univ _ _ _ _
    (fun i => mul_nonneg (hu i) (hf' i)) hv hu (fun i => mul_nonneg (hv i) (hf' i))
  intro i k
  rw [mul_right_comm, ← mul_assoc]
  exact mul_le_mul (h i k) (hm' le_sup_left) (hf' i) (mul_nonneg (hu _) (hv _))

include hf hm hd hu in
theorem forced_gap_le :
    0 ≤ forcedMean w f a.toFinset j true - forcedMean w f a.toFinset j false ∧
      forcedMean w f a.toFinset j true - forcedMean w f a.toFinset j false ≤ siteInfluence w f j := by
  have ht (e) : 0 < ∑ y, tilt w a.toFinset j e y := by
    rw [tilt_total hw a j b hd hu]
    exact one_pos
  have ha (e) : 0 ≤ atSite w j e := pinned_nonneg hw _ _
  have hb (e) : 0 < ∑ y, atSite w j e y := pinned_total_pos hw _ _
  constructor
  · apply ge_of_tendsto' (forced_gap_tendsto hw a j b (fun _ => false) hd hu f)
    intro r
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ =>
      sub_nonneg.mpr (hm (forced_le hw hl a j b _ u)))
  · have upper := compare_supported (tilt_nonneg hw a.toFinset j true) (ha true)
      (ht true) (hb true) (tilt_true_cross hw hl j a.toFinset) hf hm
    have lower := compare_supported (ha false) (tilt_nonneg hw a.toFinset j false)
      (hb false) (ht false) (tilt_false_cross hw hl j a.toFinset) hf hm
    simpa only [forced_sum, siteInfluence, mean, tilt_total hw a j b hd hu, div_one]
      using sub_le_sub upper lower

end
end PolymerGas.Percolation
