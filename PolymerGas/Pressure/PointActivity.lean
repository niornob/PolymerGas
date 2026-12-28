import PolymerGas.Pressure.HistoryContinuity
import PolymerGas.Point.SmallLabels

namespace PolymerGas.Pressure
open Cubical Point
open scoped Classical
noncomputable section

theorem point_activity_continuous {N D L : ℕ} [NeZero N] [NeZero L] (β : ℝ)
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (M : ℕ) [NeZero M]
    (x : SmallLabel N D L) :
    Continuous (fun s : Sources N (Link D L) =>
      smallWeight β J K (shiftSource s) (clockSource s) M x) := by
  classical
  unfold smallWeight
  apply Continuous.mul
  · unfold fieldWeight grouped
    apply continuous_finset_sum
    intro u hu
    unfold fixedWeight
    split
    · split
      · unfold spatialWeight
        have hedges : Continuous (fun s : Sources N (Link D L) =>
            ∏ b, edgeWeight β (shiftSource s b) (clockSource s b)
              (edgeAt (torus (ZMod N) D L) u b)) := by
          apply continuous_finset_prod
          intro b hb
          exact edge_continuous β b (edgeAt (torus (ZMod N) D L) u b)
        exact (((continuous_const.mul hedges).mul continuous_const).mul continuous_const)
      · exact continuous_const
    · exact continuous_const
  · exact continuous_const

end
end PolymerGas.Pressure
