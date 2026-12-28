import PolymerGas.Thermal.CompressedTrace

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Pressure Duality Quantum
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {N p r : ℕ} [NeZero N] {X Y : Cellular (ZMod N)}
    (P : SpatialPair X Y p r) (u w : HermitianData X p)
    {β E : ℝ} (hβ : 0 ≤ β) (m : ℕ) [NeZero m]

theorem step_layers (t : ℝ) :
    stepMatrix u t = symLayer (Hz X p u.K u.f) (Hx X p u.J u.g) t := by
  unfold stepMatrix symStep halfZ fullX symLayer
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_div,← Complex.ofReal_neg,
    ← Complex.ofReal_neg, Complex.coe_smul,Complex.coe_smul]

include P hβ

theorem step_comparison (he : editCost u w ≤ E) :
    powerTrace (stepMatrix u (β/m)) m ≤
      Real.exp (β*E) * powerTrace (stepMatrix w (β/m)) m := by
  rw [powerTrace,powerTrace,stepMatrix,stepMatrix,sym_trace,sym_trace]
  exact (compare_transfer u w P hβ m he).2

theorem selected_comparison (he : editCost u w ≤ E)
    {Q : Op N (X.cell (p+1))} (hQ : Qᴴ = Q) (hi : Q*Q = Q)
    (hcomm : Commute (stepMatrix w (β/m)) Q) :
    Real.exp (-(β*E)) * (trace (Q * stepMatrix w (β/m) ^ m)).re ≤
      (trace (Q * stepMatrix u (β/m) ^ m)).re := by
  have hF := step_psd P u (β/m)
  have hG := step_psd P w (β/m)
  have ht : 0 ≤ β/(m:ℝ) := div_nonneg hβ (by positivity)
  have hn := (Complex.nonneg_iff.mp (trace_pair_nonneg
    (show Q.PosSemidef by
      have hr := (show (1 : Op N (X.cell (p+1))).PosSemidef from Matrix.PosSemidef.one).mul_mul_conjTranspose_same Q
      rwa [Matrix.mul_one,hQ,hi] at hr) (hG.pow m))).1
  have h := deletion_bound u w |>.trans he
  refine le_trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hβ))) hn) ?_
  rw [step_layers] at hF hG hcomm
  rw [step_layers,step_layers]
  have hL := symLayer_trace (self_z u) (self_x u P) (self_z w) (self_x w P)
    (shifts_commute P _ _ _ _) (clocks_commute _ _ _ _) ht hF hG hQ hi hcomm m
  rwa [mul_div_cancel₀ β (NeZero.ne (m:ℝ))] at hL

end
end PolymerGas.Thermal
