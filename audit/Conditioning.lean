import PolymerGas

#check PolymerGas.Gauge.columnSpace_update
#print PolymerGas.Gauge.columnSpace_update
#print axioms PolymerGas.Gauge.columnSpace_update
#check PolymerGas.Gauge.openCount_update
#print PolymerGas.Gauge.openCount_update
#print axioms PolymerGas.Gauge.openCount_update
#check PolymerGas.Gauge.openRank_columnSpace
#print PolymerGas.Gauge.openRank_columnSpace
#print axioms PolymerGas.Gauge.openRank_columnSpace
#check PolymerGas.Gauge.openRank_update
#print PolymerGas.Gauge.openRank_update
#print axioms PolymerGas.Gauge.openRank_update
#check PolymerGas.Gauge.betti_update
#print PolymerGas.Gauge.betti_update
#print axioms PolymerGas.Gauge.betti_update
#check PolymerGas.Gauge.oddsWeight_update
#print PolymerGas.Gauge.oddsWeight_update
#print axioms PolymerGas.Gauge.oddsWeight_update
#check PolymerGas.Percolation.givenRest
#print PolymerGas.Percolation.givenRest
#check PolymerGas.Percolation.givenRest_mono
#print PolymerGas.Percolation.givenRest_mono
#print axioms PolymerGas.Percolation.givenRest_mono
#check PolymerGas.Percolation.sum_forced
#print PolymerGas.Percolation.sum_forced
#print axioms PolymerGas.Percolation.sum_forced
#check PolymerGas.Percolation.marginal_bounds
#print PolymerGas.Percolation.marginal_bounds
#print axioms PolymerGas.Percolation.marginal_bounds
#check PolymerGas.Percolation.pinned
#print PolymerGas.Percolation.pinned
#check PolymerGas.Percolation.pinned_empty
#print PolymerGas.Percolation.pinned_empty
#print axioms PolymerGas.Percolation.pinned_empty
#check PolymerGas.Percolation.pinned_nonneg
#print PolymerGas.Percolation.pinned_nonneg
#print axioms PolymerGas.Percolation.pinned_nonneg
#check PolymerGas.Percolation.pinned_cross
#print PolymerGas.Percolation.pinned_cross
#print axioms PolymerGas.Percolation.pinned_cross
#check PolymerGas.Percolation.pinned_total_pos
#print PolymerGas.Percolation.pinned_total_pos
#print axioms PolymerGas.Percolation.pinned_total_pos
#check PolymerGas.Percolation.pinned_mean_mono
#print PolymerGas.Percolation.pinned_mean_mono
#print axioms PolymerGas.Percolation.pinned_mean_mono
#check PolymerGas.Percolation.pinned_fkg
#print PolymerGas.Percolation.pinned_fkg
#print axioms PolymerGas.Percolation.pinned_fkg
#check PolymerGas.Gauge.sigmoid
#print PolymerGas.Gauge.sigmoid
#check PolymerGas.Gauge.sigmoid_pos
#print PolymerGas.Gauge.sigmoid_pos
#print axioms PolymerGas.Gauge.sigmoid_pos
#check PolymerGas.Gauge.sigmoid_lt_one
#print PolymerGas.Gauge.sigmoid_lt_one
#print axioms PolymerGas.Gauge.sigmoid_lt_one
#check PolymerGas.Gauge.sigmoid_mono
#print PolymerGas.Gauge.sigmoid_mono
#print axioms PolymerGas.Gauge.sigmoid_mono
#check PolymerGas.Gauge.opening_mono
#print PolymerGas.Gauge.opening_mono
#print axioms PolymerGas.Gauge.opening_mono
#check PolymerGas.Gauge.opening_cases
#print PolymerGas.Gauge.opening_cases
#print axioms PolymerGas.Gauge.opening_cases
#check PolymerGas.Gauge.opening_bounds
#print PolymerGas.Gauge.opening_bounds
#print axioms PolymerGas.Gauge.opening_bounds
#check PolymerGas.Gauge.siteProb
#print PolymerGas.Gauge.siteProb
#check PolymerGas.Gauge.site_bounds
#print PolymerGas.Gauge.site_bounds
#print axioms PolymerGas.Gauge.site_bounds
#check PolymerGas.Gauge.site_variance
#print PolymerGas.Gauge.site_variance
#print axioms PolymerGas.Gauge.site_variance
#check PolymerGas.Gauge.projectBoundary
#print PolymerGas.Gauge.projectBoundary
#check PolymerGas.Gauge.inclusion_zero_iff
#print PolymerGas.Gauge.inclusion_zero_iff
#print axioms PolymerGas.Gauge.inclusion_zero_iff
#check PolymerGas.Gauge.supportedBoundary
#print PolymerGas.Gauge.supportedBoundary
#check PolymerGas.Gauge.supportedBoundary_injective
#print PolymerGas.Gauge.supportedBoundary_injective
#print axioms PolymerGas.Gauge.supportedBoundary_injective
#check PolymerGas.Gauge.range_supportedBoundary
#print PolymerGas.Gauge.range_supportedBoundary
#print axioms PolymerGas.Gauge.range_supportedBoundary
#check PolymerGas.Gauge.image_rank_balance
#print PolymerGas.Gauge.image_rank_balance
#print axioms PolymerGas.Gauge.image_rank_balance

namespace PolymerGas.Review
open Percolation Gauge Function
open scoped Classical
noncomputable section

private def oneColumn (a : ZMod 3) : Cellular (ZMod 3) where
  cell _ := Unit
  bd d := Matrix.of fun _ _ => if d = 1 then a else 0
  square d := by
    ext i j
    by_cases hd : d = 1
    · subst d
      norm_num [Matrix.mul_apply]
    · simp [Matrix.mul_apply,hd]

private theorem oneColumn_rank (a : ZMod 3) :
    openRank (oneColumn a) 0 (update ⊥ () true) =
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({fun _ : Unit => a} : Set (Unit → ZMod 3))) := by
  let X := oneColumn a
  have hz : update (⊥ : OpenSet X 0) () false = ⊥ := by
    funext i
    cases i
    exact update_self _ _ _
  haveI : IsEmpty (OpenCells X 0 ⊥) := ⟨fun c => by simpa using c.property⟩
  rw [openRank_columnSpace, columnSpace_update, hz, columnSpace_eq_bot_of_isEmpty, bot_sup_eq]
  rfl

example : openRank (oneColumn 0) 0 (update ⊥ () true) = 0 := by
  rw [oneColumn_rank]
  change Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({0} : Set (Unit → ZMod 3))) = 0
  rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]

example : openRank (oneColumn 1) 0 (update ⊥ () true) = 1 := by
  rw [oneColumn_rank]
  apply finrank_span_singleton
  intro h
  exact one_ne_zero (congrFun h ())

example : sigmoid (0 - Real.log 3) * (1 - sigmoid 0) = 1/8 := by
  norm_num [sigmoid, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3)]

example (z : Bool → Bool) :
    mean (pinned (fun _ => 1) Finset.univ z) (fun x => if x true then 1 else 0) =
      if z true then 1 else 0 := by
  have he (x : Bool → Bool) : pinned (fun _ => 1) Finset.univ z x =
      if x = z then 1 else 0 := by
    simp [pinned, funext_iff]
  simp only [mean, he, ite_mul, zero_mul, one_mul]
  simp

example (z : Bool → Bool) :
    mean (pinned (fun _ => 1) {false} z) (fun x => if x true then 1 else 0) = 1/2 := by
  let w := pinned (fun _ => 1) {false} z
  have ht : 0 < ∑ x, w x := pinned_total_pos (fun _ => one_pos) _ _
  have he (x : Bool → Bool) : w (update x true true) = w x := by
    simp [w,pinned]
  have h := sum_forced w true true
  simp only [he] at h
  change mean w _ = _
  unfold mean
  simp only [mul_ite, mul_one, mul_zero]
  rw [div_eq_iff ht.ne']
  linarith

example (z : Bool → Bool) :
    mean (pinned (fun _ => 1) ∅ z) (fun x => if x true then 1 else 0) =
      mean (fun _ => 1) (fun x : Bool → Bool => if x true then 1 else 0) := by
  rw [pinned_empty]

end
end PolymerGas.Review
