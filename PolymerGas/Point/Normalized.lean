import PolymerGas.Point.Products

/-! The point-charge gas before grouping by support. The reference factor is independent of both source arrays. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)
    (σ : X.Col ((0:ℤ)+1+1))

def pointFactor :=
  (Nat.card (LinearMap.ker (X.d ((0:ℤ)+1))) : ℂ) * reference X β J K

theorem point_factor_ne (hb : 0 ≤ β) (hJ : ∀ a, 0 ≤ J a) :
    pointFactor X β J K ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (mul_ne_zero
    (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_))
  exact Complex.ofReal_ne_zero.mpr (base_pos hb (hJ a)).ne'

theorem normalized_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      pointFactor X β J K =
    ∑ u : ZMod M → Layer X, ∑ σ, spatialWeight X β J K g f u σ * characterFactor X u σ := by
  have hn : (Nat.card (LinearMap.ker (X.d ((0:ℤ)+1))) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [point_trace,pointFactor,mul_div_mul_left _ _ hn, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [product_ratio,div_mul_eq_mul_div]
  rfl

theorem phase_norm :
    ‖characterFactor X u σ‖ ≤ 1 := by
  by_cases he : σ ∉ LinearMap.range (X.d ((0:ℤ)+1)) ∨ xi X u ≠ X.d 0 (charge X u) ∨
      nu X u ∉ LinearMap.range (X.boundary (0+1))
  · rw [point_obstruction X u σ he,norm_zero]
    exact zero_le_one
  push Not at he
  obtain ⟨hs,hx,F,hF⟩ := he
  rw [point_phase X u σ hs hx F hF,AddChar.norm_apply]

end
end PolymerGas.Point
