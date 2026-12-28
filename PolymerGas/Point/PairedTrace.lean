import PolymerGas.Activity.TraceGas
import PolymerGas.Duality.Trotter

namespace PolymerGas.Point
open Quantum Duality ZMod Matrix
open scoped Classical
noncomputable section

theorem paired_trace {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (M : ℕ) [NeZero M] (τ : ℂ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g f : X.cell (p+1) → ZMod N → ℂ) :
    Matrix.trace ((transfer X p τ J K g f)^M) =
    Matrix.trace ((transfer Y s τ (P.dualJ K) (P.dualK J) (P.dualG f) (P.dualH g))^M) := by
  rw [PolymerGas.Activity.trace_partition, PolymerGas.Activity.trace_partition]
  exact PolymerGas.Duality.SpatialPair.trotter P M τ J K g f 0 0

end
end PolymerGas.Point
