import PolymerGas.Gauge.RandomCluster
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The denominator of skeleton homology is the open boundary space
with its codomain restricted to the ambient cycles. -/
namespace PolymerGas.Gauge
noncomputable section

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

def openRank := Module.finrank (ZMod N) (LinearMap.range (openBoundary X p y))

theorem betti_add_openRank :
    betti X p y + openRank X p y =
      Module.finrank (ZMod N) (LinearMap.ker (X.boundary p)) := by
  let f := openBoundary X p y
  let g := f.codRestrict (LinearMap.ker (X.boundary p)) (open_square X p y)
  have hk : LinearMap.ker g = LinearMap.ker f := by
    ext v
    simp only [LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hr : Module.finrank (ZMod N) (LinearMap.range g) =
      Module.finrank (ZMod N) (LinearMap.range f) := by
    apply Nat.add_right_cancel (m := Module.finrank (ZMod N) (LinearMap.ker f))
    conv_lhs => arg 2; rw [← hk]
    rw [g.finrank_range_add_finrank_ker, f.finrank_range_add_finrank_ker]
  unfold openRank
  rw [← show Module.finrank (ZMod N) (LinearMap.range g) =
      Module.finrank (ZMod N) (LinearMap.range (openBoundary X p y)) from hr]
  exact (LinearMap.range g).finrank_quotient_add_finrank

end
end PolymerGas.Gauge
