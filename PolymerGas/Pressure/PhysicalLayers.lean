import PolymerGas.Duality.Hermitian
import PolymerGas.Quantum.Kernels
import PolymerGas.Pressure.TraceComparison

/-! Couplings and sources may change arbitrarily within each commuting layer. -/

namespace PolymerGas.Pressure
open Matrix Quantum Duality
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

theorem clocks_commute (K K' : X.cell (p+1+1) → ℂ) (f f' : X.cell (p+1) → ZMod N → ℂ) :
    Commute (Hz X p K f) (Hz X p K' f') := by
  show _ * _ = _ * _
  rw [Hz_diagonal,Hz_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem shifts_commute (P : SpatialPair X Y p s)
    (J J' : X.cell p → ℂ) (g g' : X.cell (p+1) → ZMod N → ℂ) :
    Commute (Hx X p J g) (Hx X p J' g') := by
  show _ * _ = _ * _
  apply P.D_bijective.injective
  rw [P.D_mul,P.D_mul,P.D_Hx,P.D_Hx]
  split
  · exact (clocks_commute _ _ _ _).eq
  · exact (clocks_commute _ _ _ _).eq

theorem transfer_layers (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ) (M : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g f : X.cell (p+1) → ZMod N → ℂ) :
    trace ((transfer X p (↑(β/M : ℝ)) J K g f)^M) =
      layerTrace (Hz X p K f) (Hx X p J g) β M := by
  unfold layerTrace transfer
  rw [← Complex.ofReal_neg, Complex.coe_smul, Complex.coe_smul]

end
end PolymerGas.Pressure
