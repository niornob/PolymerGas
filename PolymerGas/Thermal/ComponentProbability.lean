import PolymerGas.Thermal.ComponentGas
import PolymerGas.Point.GridPair

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure

variable {N D L k q m : ℕ} [NeZero N] [NeZero L] [NeZero m]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ) (n : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable (T : TimeBlocks (n+2) m) (r : ℕ)
open Filter Topology Matrix

variable (hb : 0 ≤ β)

include hb in
theorem component_probability :
    fullGas h (refinedE u β n) (refinedM h u β n) T ≠ 0 ∧
    trace (event (X) (k+1) (componentEvent h r) *
      symState (X) (k+1) u.J u.K u.g u.f β (n+1)) = componentRatio h u β n T r ∧
    0 ≤ (componentRatio h u β n T r).re ∧ (componentRatio h u β n T r).re ≤ 1 := by
  obtain ⟨hne,he,hlo,hhi⟩ :=
    syndrome_ratio (Point.gridPair N D L (k+1) (q+1) (by omega)) u hb n (componentEvent h r)
  rw [← unrestricted_gas h u β n T,component_ratio_eq,← he]
  exact ⟨hne,rfl,hlo,hhi⟩

omit [NeZero m] in
include hb in
theorem component_limit (b : ℕ → ℕ) [∀ j, NeZero (b j)]
    (B : ∀ j, TimeBlocks (j+2) (b j)) :
    Tendsto (fun j => (componentRatio h u β j (B j) r).re)
      atTop (𝓝 (probability (X) (k+1) (componentEvent h r)
        (gibbsState (X) (k+1) u.J u.K u.g u.f β))) := by
  simp_rw [component_ratio_eq]
  exact ratio_limit (Point.gridPair N D L (k+1) (q+1) (by omega)) u hb (componentEvent h r)

end
end PolymerGas.Thermal
