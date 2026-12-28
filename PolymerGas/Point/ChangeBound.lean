import PolymerGas.Point.PointProjection

/-! Uniform bounds on the effect of fixing a large family and the total size of the correction. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem change_bound (hd : 3 ≤ D) (hl : 16 ≤ L) {γ : ℝ}
    (h : TestBound (doubleWeight β J K g f M γ) (fieldCost γ))
    (A : Finset (TorusField N D L)) (hA : A ⊆ bigRoster N D L) :
    changeCost (smallWeight β J K g f M) (smallCost γ) (outerMultiplier A) ≤
      ∑ a ∈ A, fieldCost γ a := by
  let S := (Finset.univ : Finset (SmallLabel N D L)).image Subtype.val
  have hh : ∀ x ∈ S, (∃ r, AtRoot r x) ∧ ¬ Large x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have he := family_test h (fun x => by unfold doubleWeight; positivity) A S
    (fun _ hx => (mem_big.mp (hA hx)).1) (fun x hx => (hh x hx).1) (fun x hx => (hh x hx).2)
  unfold S at he
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)] at he
  simpa only [changeCost,outerMultiplier,small_weight_norm β J K g f M hd hl,smallCost,
    doubleWeight] using he

def pointError (N D L : ℕ) (q x u : ℝ) :=
  Real.exp (volumeTail D L (faceSum N (spatialDegree D) D x)
    (edgeSum N (spatialDegree D) D q x u)) - 1

theorem point_error_zero (N D : ℕ) (q x u : ℝ) :
    Tendsto (fun L => pointError N D L q x u) atTop (nhds 0) := by
  simpa only [pointError, Real.exp_zero,sub_self] using
    ((volume_tail_zero D (faceSum N (spatialDegree D) D x)
      (edgeSum N (spatialDegree D) D q x u)).rexp.sub_const 1)

theorem allowance_bound
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    allowance (bigRoster N D L) (bigMass β J K g f M) (fieldCost (gamma (ratio N β B))) ≤
      pointError N D L (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1) :=
  sub_le_sub_right (Real.exp_le_exp.mpr
    (lattice_point_large_bound β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h (bigRoster N D L)
      (fun _ hx => (mem_big.mp hx).1) (fun _ hx => (mem_big.mp hx).2))) 1

end
end PolymerGas.Point
