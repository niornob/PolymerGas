import PolymerGas.Pressure.ModeAnalytic
import PolymerGas.Point.SquarePressure

/-! The two source slots depend continuously on the full array. The trace constraints and phases are independent of it. -/

namespace PolymerGas.Pressure
open Quantum Cubical Point
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

theorem amplitude_continuous (side : Mode N → Mode N ⊕ Mode N) (t : ℂ) (i : I)
    (u : Insertion N) :
    Continuous (fun s : Sources N I => amplitude t (readMode side s i) u) := by
  cases u with
  | none => exact continuous_const
  | some e =>
    simp only [amplitude,Gas.coeff,Fourier.transform_apply,Vpar]
    refine ((continuous_const.mul (continuous_finset_sum _ (fun j _ => continuous_const.mul
      ((source_polynomial side i j).const_mul t).cexp.continuous))).div_const _).sub continuous_const

theorem edge_continuous {M : ℕ} [NeZero M] (β : ℝ) (i : I) (u : EdgeHistory N M) :
    Continuous (fun s : Sources N I => edgeWeight β (shiftSource s i) (clockSource s i) u) := by
  unfold edgeWeight history
  apply continuous_finset_prod
  rintro (j | j) _
  · exact amplitude_continuous Sum.inl _ i _
  · exact amplitude_continuous Sum.inr _ i _

variable {L : ℕ} [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (M : ℕ) [NeZero M]

theorem square_activity_continuous (x : SquareLabel N L) :
    Continuous (fun s : Sources N (Link 2 L) =>
      squareActivity β J K (shiftSource s) (clockSource s) M x) := by
  unfold squareActivity squareWeight doubleGrouped
  apply continuous_finset_sum
  intro u _
  apply continuous_finset_sum
  intro v _
  unfold doubleFixed
  split
  · unfold doubleWeightLocal
    exact ((((continuous_const.mul (continuous_finset_prod _ (fun b _ =>
      edge_continuous β b (edgeAt (torus (ZMod N) 2 L) u b)))).mul continuous_const).mul
      continuous_const).mul continuous_const)
  · exact continuous_const

end
end PolymerGas.Pressure
