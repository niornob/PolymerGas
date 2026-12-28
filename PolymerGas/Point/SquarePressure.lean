import PolymerGas.Point.SquareFactor
import PolymerGas.Point.SquareReferenceSize
import PolymerGas.Point.SquareReal

/-! Finite neutral pressure on the square torus, with the connected-series logarithm real at zero sources. -/

namespace PolymerGas.Point
open Gas Quantum Cubical Cluster Filter ComplexConjugate
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def squareTraceLog := (squareReference β J K N : ℂ) +
  clusterLog squareKernel (squareActivity β J K g f M)

def squarePressure := squareTraceLog β J K g f M / (L:ℂ)^2

def squarePressureCost (N : ℕ) (β B : ℝ) :=
  referenceCost N 2 β B B + (sitesPerCell 2:ℝ) * gamma (ratio N β B)

theorem square_trace_exp {γ : ℝ} (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c)
    (hc : SquareExpansion (squareActivity β J K g f M) γ) :
    Complex.exp (squareTraceLog β J K g f M) =
    Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) := by
  rw [squareTraceLog,Complex.exp_add,square_reference_exp β J K N hb hj hk,hc.2.2.2.1,
    ← square_gas_trace β J K g f M hb hj hk,
    mul_div_cancel₀ _ (double_factor_ne (torus (ZMod N) 2 L) β J K hb hj hk)]

theorem square_pressure_real : (squarePressure (N := N) β J K 0 0 M).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [squarePressure,squareTraceLog,map_div₀,map_pow,map_natCast,map_add,
    Complex.conj_ofReal,square_cluster_real]

theorem eventually_square_pressure {β B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (g f : Link 2 L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    let Z := Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M)
    let P := squarePressure β J K g f M
    let C := squarePressureCost N β B
    (squarePressure (N := N) β J K 0 0 M).im = 0 ∧
    Complex.exp ((L:ℂ)^2 * P) = Z ∧ ‖P‖ ≤ C ∧ Real.exp (-(C * (L:ℝ)^2)) ≤ ‖Z‖ := by
  filter_upwards [eventually_square_expansion hb hB h] with L hc
  intro _ M _ J K g f hj hjb hk hkb hg hf hs
  have ht := hc M J K g f hj hjb hk hkb hg hf hs
  have he := square_trace_exp β J K g f M hb hj hk ht
  have hm : ‖squareTraceLog β J K g f M‖ ≤ squarePressureCost N β B * (L:ℝ)^2 := by
    rw [squarePressureCost,add_mul,mul_right_comm (sitesPerCell 2:ℝ)]
    exact (norm_add_le _ _).trans (add_le_add
      (square_reference_size β J K N hb hj hjb hk hkb) ht.2.2.2.2.2.1)
  refine ⟨square_pressure_real β J K M,?_,?_,?_⟩
  · have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [squarePressure,mul_div_cancel₀ _ (pow_ne_zero _ hn),he]
  · rw [squarePressure,norm_div,norm_pow,Complex.norm_natCast]
    have hp : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    exact (div_le_iff₀ (pow_pos hp _)).mpr hm
  · rw [← he,Complex.norm_exp,Real.exp_le_exp]
    exact (neg_le_neg hm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))

end
end PolymerGas.Point
