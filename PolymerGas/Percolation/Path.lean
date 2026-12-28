import PolymerGas.Percolation.Sampling

/-! Cylinder masses telescope along the ordered sites. The rounded path
products converge without dividing by the mass of any rounded prefix. -/
namespace PolymerGas.Percolation
open Filter Topology
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def cylMass (w : (I → Bool) → ℝ) (s : Finset I) (x : I → Bool) :=
  ∑ y, pinned w s x y

def bitMass (e : Bool) (q : ℝ) : ℝ := if e then q else 1 - q

def path (w : (I → Bool) → ℝ) (adjust : ℝ → ℝ) (x : I → Bool) :
    List I → Finset I → ℝ
  | [], _ => 1
  | j::l, s => bitMass (x j) (adjust (nextBit w s j x)) * path w adjust x l (insert j s)

variable {w : (I → Bool) → ℝ} (hw : ∀ x, 0 < w x) (x : I → Bool)

theorem cylMass_univ : cylMass w Finset.univ x = w x := by
  unfold cylMass
  rw [Finset.sum_eq_single x]
  · simp [pinned]
  · intro y _ hne
    exact if_neg (fun h => hne (funext fun i => h i (Finset.mem_univ i)))
  · simp

include hw

theorem cylMass_step (s : Finset I) (j : I) :
    cylMass w (insert j s) x = cylMass w s x * bitMass (x j) (nextBit w s j x) := by
  have he (y : I → Bool) : pinned w (insert j s) x y =
      if y j = x j then pinned w s x y else 0 := by
    by_cases h : y j = x j <;> simp [pinned, h]
  have hm : cylMass w s x * nextBit w s j x =
      ∑ y, pinned w s x y * (if y j then 1 else 0) := by
    unfold cylMass nextBit mean
    rw [mul_div_cancel₀ _ (pinned_total_pos hw s x).ne']
  cases h : x j
  · rw [bitMass, if_neg (by decide), mul_sub, mul_one, hm, cylMass, cylMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases hy : y j <;> simp [he, h, hy]
  · rw [bitMass, if_pos rfl, hm, cylMass]
    apply Finset.sum_congr rfl
    intro y _
    cases hy : y j <;> simp [he, h, hy]

theorem path_telescope (l : List I) (s : Finset I) :
    cylMass w s x * path w id x l s = cylMass w (l.toFinset ∪ s) x := by
  induction l generalizing s with
  | nil => simp [path]
  | cons j l ih =>
    rw [path, id_eq, ← mul_assoc, ← cylMass_step hw, ih]
    simp

theorem path_law (l : List I) (hl : l.toFinset = Finset.univ) :
    path w id x l ∅ = w x / ∑ y, w y := by
  have h := path_telescope hw x l ∅
  rw [hl, Finset.union_empty, cylMass_univ, cylMass, pinned_empty, mul_comm] at h
  exact (eq_div_iff (total_pos hw).ne').mpr h

theorem path_tendsto (l : List I) (s : Finset I) :
    Tendsto (fun r => path w (rounded r) x l s) atTop (𝓝 (path w id x l s)) := by
  induction l generalizing s with
  | nil => simp only [path]; exact tendsto_const_nhds
  | cons j l ih =>
    simp only [path, id]
    refine Tendsto.mul ?_ (ih (insert j s))
    have h := rounded_tendsto _ (nextBit_nonneg hw s j x)
    cases hx : x j
    · exact tendsto_const_nhds.sub h
    · exact h

end
end PolymerGas.Percolation
