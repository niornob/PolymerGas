import PolymerGas.Point.SmallLabels

/-! Apply the abstract cluster expansion to the small gas before the large-family projection. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]

variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem small_kp (hd : 3 ≤ D) (hl : 16 ≤ L) {γ : ℝ}
    (h : TestBound (doubleWeight β J K g f M γ) (fieldCost γ)) :
    KP pointKernel (smallWeight β J K g f M) (smallCost γ) := by
  intro a
  let S := (Finset.univ : Finset (SmallLabel N D L)).image Subtype.val
  have hh : ∀ x ∈ S, (∃ r, AtRoot r x) ∧ ¬ Large x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have he := h a.val a.property.1 S (fun x hx => (hh x hx).1) (fun x hx => (hh x hx).2)
  unfold S at he
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)] at he
  simpa only [pointKernel,small_weight_norm β J K g f M hd hl,smallCost,doubleWeight,mul_assoc]
    using he

def SmallExpansion (z : SmallLabel N D L → ℂ) (γ : ℝ) :=
  Marked pointKernel z (smallCost γ) ∧ Summable (logCoeff pointKernel z) ∧
  Complex.exp (clusterLog pointKernel z) = partition pointKernel z ∧
  partition pointKernel z ≠ 0 ∧ ∀ b : ℝ, Summable (tailTerm pointKernel z (smallCost γ) b) ∧
    ∑' n, tailTerm pointKernel z (smallCost γ) b n ≤
      (∑ x, ‖z x‖ * Real.exp (2 * smallCost γ x)) * Real.exp (-b)

theorem small_expansion (hd : 3 ≤ D) (hl : 16 ≤ L) {γ : ℝ}
    (h : TestBound (doubleWeight β J K g f M γ) (fieldCost γ)) :
    SmallExpansion (smallWeight β J K g f M) γ :=
  kp_expansion _ _ _ (kernel_symmetric hd hl) kernel_norm (small_kp β J K g f M hd hl h)

theorem eventually_small_expansion {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (g f : Link D L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    SmallExpansion (smallWeight β J K g f M) (gamma (ratio N β B)) := by
  filter_upwards [point_kp hb ha hB hs₀ h,eventually_ge_atTop 16] with L hc hL
  intro _ M _ J K g f hj hjb hk hg hf hs
  exact small_expansion β J K g f M h.dimension hL (hc M J K g f hj hjb hk hg hf hs)

end
end PolymerGas.Point
