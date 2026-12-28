import PolymerGas.Point.DoubleRatio
import PolymerGas.Point.PointReference
namespace PolymerGas.Point
open Cubical
open scoped Classical
noncomputable section
variable {L : ℕ} [NeZero L]
def squareReference (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (N : ℕ) :=
  (Fintype.card (Link 2 L) : ℝ) * Real.log N + (∑ a, Real.log (starBase N β (J a))) +
    ∑ c, Real.log (starBase N β (K c))

theorem square_reference_exp (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (N : ℕ)
    [NeZero N] (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c) :
    Complex.exp (squareReference β J K N) = doubleFactor (torus (ZMod N) 2 L) β J K := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  rw [← Complex.ofReal_exp, squareReference, Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum]
  have hN : Real.exp ((Fintype.card (Link 2 L) : ℝ) * Real.log N) = N ^ Fintype.card (Link 2 L) := by
    rw [Real.exp_nat_mul, Real.exp_log hn]
  simp only [hN, Real.exp_log (base_pos hb (hj _)), Real.exp_log (base_pos hb (hk _)),
    Complex.ofReal_mul, Complex.ofReal_prod, doubleFactor, centerFactor, stateCount]
  rw [Complex.ofReal_pow,Complex.ofReal_natCast,mul_assoc]
  rfl

end
end PolymerGas.Point
