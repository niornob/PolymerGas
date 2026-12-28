import PolymerGas.Point.GridTrace
import PolymerGas.Point.PairedTrace
import PolymerGas.Point.MirrorData

/-! The full neutral transfer trace is unchanged by cubical duality, including both source permutations. -/

namespace PolymerGas.Point
open Quantum Duality Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R D L
local notation "Y" => dualGrid R D L

theorem mirror_trace {p s : ℕ} (hd : p+1+(s+1) = D)
    (J : (X).cell p → ℝ) (K : (X).cell (p+1+1) → ℝ)
    (g f : (X).cell (p+1) → ZMod N → ℂ)
    (β : ℝ) (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X p (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) =
    Matrix.trace ((transfer X s (↑(β/M : ℝ))
      (fun a => mirrorJ hd K a) (fun c => mirrorK hd J c) (mirrorG hd f) (mirrorF hd g))^M) := by
  let P := gridPair N D L p s hd
  exact (paired_trace P M (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f).trans
    (grid_trace s (↑(β/M : ℝ)) (P.dualJ (fun c => K c)) (P.dualK (fun a => J a))
      (P.dualG f) (P.dualH g) M)

end
end PolymerGas.Point
