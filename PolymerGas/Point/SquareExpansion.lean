import PolymerGas.Point.SquareMass
import PolymerGas.Point.SmallLogBound

/-! Uniform convergence and a volume bound for the gas of connected square profiles. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]

theorem square_kp {z : SquareLabel N L → ℂ} {γ C : ℝ}
    (h : SquareMass (fun x => ‖z x‖ * Real.exp (2 * labelCost γ x)) C)
    (hc : ∀ v k : ℕ, (1+(squareDegree:ℝ)) * ((v:ℝ)+k) * C ≤ squareCost γ v k) :
    KP squareKernel z (labelCost γ) := by
  intro a
  simp only [mul_assoc]
  exact (square_contact_mass h a).trans (hc _ _)

def SquareExpansion (z : SquareLabel N L → ℂ) (γ : ℝ) :=
  KP squareKernel z (labelCost γ) ∧ Marked squareKernel z (labelCost γ) ∧
  Summable (logCoeff squareKernel z) ∧
  Complex.exp (clusterLog squareKernel z) = partition squareKernel z ∧
  partition squareKernel z ≠ 0 ∧
  ‖clusterLog squareKernel z‖ ≤ (sitesPerCell 2:ℝ) * (L:ℝ)^2 * γ ∧
  ∀ b : ℝ, Summable (tailTerm squareKernel z (labelCost γ) b) ∧
    ∑' n, tailTerm squareKernel z (labelCost γ) b n ≤
      (sitesPerCell 2:ℝ) * (L:ℝ)^2 * γ * Real.exp (-b)

theorem square_expansion {z : SquareLabel N L → ℂ} {γ C : ℝ}
    (h : SquareMass (fun x => ‖z x‖ * Real.exp (2 * labelCost γ x)) C)
    (hc : ∀ v k : ℕ, (1+(squareDegree:ℝ)) * ((v:ℝ)+k) * C ≤ squareCost γ v k) :
    SquareExpansion z γ := by
  have hk := square_kp h hc
  obtain ⟨hm,hs,he,hn,ht⟩ := kp_expansion _ _ _ square_kernel_symm square_kernel_norm hk
  have hC : C ≤ γ := by
    have hu := hc 1 0
    simp only [Nat.cast_one,Nat.cast_zero,add_zero,mul_one,squareCost] at hu
    exact (le_mul_of_one_le_left (square_mass_nonneg h)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans hu
  have hsum := (square_total_mass h).trans (mul_le_mul_of_nonneg_left hC (by positivity))
  refine ⟨hk,hm,hs,he,hn,(kp_log_bound _ _ _ square_kernel_symm square_kernel_norm hk).trans hsum,?_⟩
  intro b
  exact ⟨(ht b).1,(ht b).2.trans (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)⟩

theorem eventually_square_expansion {β B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (g f : Link 2 L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    SquareExpansion (squareActivity β J K g f M) (gamma (ratio N β B)) := by
  filter_upwards [square_eventual_cost h] with L hc
  intro _ M _ J K g f hj hjb hk hkb hg hf hs
  exact square_expansion (square_mass β J K g f M hb hB hj hjb hk hkb hg hf hs h) hc

end
end PolymerGas.Point
