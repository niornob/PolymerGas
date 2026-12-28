import PolymerGas.Point.SquarePressure

/-! At each fixed positive inverse temperature the square torus has a positive zero-free source radius uniform in the number of slices. -/

namespace PolymerGas.Point
open Gas Quantum Cubical Filter
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

theorem eventually_square_nonzero {β B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (g f : Link 2 L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) ≠ 0 := by
  filter_upwards [eventually_square_expansion hb hB h] with L hc
  intro _ M _ J K g f hj hjb hk hkb hg hf hs
  rw [← square_trace_exp β J K g f M hb hj hk (hc M J K g f hj hjb hk hkb hg hf hs)]
  exact Complex.exp_ne_zero _

theorem square_nonzero_ball (N : ℕ) [NeZero N] {β B : ℝ} (hb : 0 < β) (hB : 0 < B) :
    ∃ s : ℝ, 0 < s ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (g f : Link 2 L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) ≠ 0 := by
  obtain ⟨ε,hε,he⟩ := square_interval N square_degree_pos hb hB
  exact ⟨ε/2,half_pos hε,eventually_square_nonzero hb.le hB.le
    (he (ε/2) (half_pos hε).le (half_lt_self hε))⟩

end
end PolymerGas.Point
