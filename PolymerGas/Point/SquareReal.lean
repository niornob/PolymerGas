import PolymerGas.Point.DoubleReal
import PolymerGas.Point.SquareExpansion
import PolymerGas.Activity.RealCluster

/-! The log defined by the connected series takes a real value at zero sources. -/

namespace PolymerGas.Point
open Gas Cubical ComplexConjugate Cluster
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (M : ℕ) [NeZero M]

theorem square_activity_real (a : SquareLabel N L) :
    conj (squareActivity β J K 0 0 M a) = squareActivity β J K 0 0 M a :=
  double_grouped_real (torus (ZMod N) 2 L) β J K a.val.vertex a.val.links a.val.tile M

theorem square_cluster_real :
    conj (clusterLog squareKernel (squareActivity (N := N) β J K 0 0 M)) =
      clusterLog squareKernel (squareActivity (N := N) β J K 0 0 M) := by
  apply Activity.cluster_real (square_activity_real (N := N) β J K M)
  intro x y _ _
  unfold squareKernel
  split <;> simp

end
end PolymerGas.Point
