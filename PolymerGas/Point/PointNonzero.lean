import PolymerGas.Point.PointStable

/-! One volume cutoff for all Trotter numbers and all arrays in the point-charge region. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter Quantum
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def Certified (γ ε : ℝ) :=
  16 ≤ L ∧ ε ≤ 1/2 ∧ TestBound (doubleWeight β J K g f M γ) (fieldCost γ) ∧
  PointStable β J K g f M ε

theorem point_certified {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (g f : Link D L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    Certified β J K g f M (gamma (ratio N β B)) (pointError N D L (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) := by
  have he := (point_error_zero N D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [point_kp hb ha hB hs₀ h,eventually_ge_atTop 16,he] with L hc hL hε
  intro _ M _ J K g f hj hjb hk hg hf hs
  have ht := hc M J K g f hj hjb hk hg hf hs
  exact ⟨hL,hε.le,ht,point_stable β J K g f M h.dimension hL hb hj ht
    (allowance_bound β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h) hε.le⟩

theorem eventually_point_nonzero {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (g f : Link D L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    Matrix.trace ((transfer (torus (ZMod N) D L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) ≠ 0 := by
  filter_upwards [point_certified hb ha hB hs₀ h] with L hc
  intro _ M _ J K g f hj hjb hk hg hf hs
  have hn := (hc M J K g f hj hjb hk hg hf hs).2.2.2.2.2.2.2.2.2.2
  intro he
  apply hn
  rw [normalizedPoint,he,zero_div]

end
end PolymerGas.Point
