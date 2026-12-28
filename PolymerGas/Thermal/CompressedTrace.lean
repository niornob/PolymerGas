import PolymerGas.Thermal.SelectedTrace
import PolymerGas.Thermal.PinCompression
import PolymerGas.Thermal.SplitLayer

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Q W : Matrix I I ℂ}

theorem compressed_trace (h : A.PosSemidef) (hB : B.PosSemidef)
    (hQ : Qᴴ = Q) (hi : Q*Q = Q) (hc : Commute A Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a • (1 : Matrix I I ℂ) ≤ W) (hle : b • (W*A*Wᴴ) ≤ B)
    (m : ℕ) [NeZero m] :
    (b*a^2)^m * (trace (Q * A^m)).re ≤ (trace (Q * B^m)).re := by
  have he : Q*A*Q = Q*A := by
    rw [Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc,hi]
  have ht := selected_trace (compressed_psd h hQ hi hc) he hB ha hb hw
    ((matrix_scale_mono (sandwich_mono (compressed_le h hQ hi hc) W) hb).trans hle) m
  rwa [compressed_pow hi hc,hQ,trace_mul_cycle,hi] at ht

open NormedSpace Pressure
open scoped Matrix.Norms.L2Operator

theorem symLayer_trace [Nonempty I] {C D : Matrix I I ℂ}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : IsSelfAdjoint C) (hd : IsSelfAdjoint D)
    (hx : Commute B D) (hz : Commute A C) {t : ℝ} (ht : 0 ≤ t)
    (hF : (symLayer A B t).PosSemidef) (hG : (symLayer C D t).PosSemidef)
    (hQ : Qᴴ = Q) (hi : Q*Q = Q) (hcomm : Commute (symLayer C D t) Q)
    (m : ℕ) [NeZero m] :
    Real.exp (-(m*t*(‖A-C‖+‖B-D‖))) * (trace (Q * symLayer C D t ^ m)).re ≤
      (trace (Q * symLayer A B t ^ m)).re := by
  have hv := exp_floor (ha.sub hc) (show 0 ≤ t/2 by positivity)
  have h := compressed_trace hG hF hQ hi hcomm (Real.exp_pos _).le
    (Real.exp_pos _).le hv (symLayer_lower ha hb hc hd hx hz ht) m
  refine le_trans (le_of_eq ?_) h
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul]
  congr 2
  ring

end
end PolymerGas.Thermal
