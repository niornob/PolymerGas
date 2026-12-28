import PolymerGas.Thermal.TupleLift
import PolymerGas.Thermal.CircleLog

/-! A purely finite sufficient condition for cancellation in the logarithm.
It refers only to connected ordered tuples with small total retained size. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure Spacetime Cluster

variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

def CircleLifts (a : ℕ) [NeZero a] : Prop :=
  ∀ n, TwoLifts (equalKernel h (8*L) a N L) (equalWeights h u t (8*L) a)
    (Sum.elim siteSize siteSize)
    (equalKernel h (16*L) a N L) (equalWeights h u t (16*L) a)
    (Sum.elim siteSize siteSize) (L/8) n

theorem paired_coeff {M m M' m' : ℕ} [NeZero M] [NeZero m] [NeZero M'] [NeZero m']
    (T : TimeBlocks M m) (T' : TimeBlocks M' m') (n : ℕ)
    (hl : TwoLifts (pairKernel h (by omega) T N L) (circleWeights h u t T)
      (Sum.elim siteSize siteSize)
      (pairKernel h (by omega) T' N L) (circleWeights h u t T')
      (Sum.elim siteSize siteSize) (L/8) n) :
    plainCoeff h u t T' n = plainCoeff h u t T n + plainCoeff h u t T n :=
  lift_count _ _ _ _ _ _ _ _ hl

theorem double_log (a : ℕ) [NeZero a] (hl : CircleLifts h u t a) :
    circleLog h u t (16*L) a = circleLog h u t (8*L) a + circleLog h u t (8*L) a := by
  have he (n) : circleCoeff h u t (16*L) a n = 2 * circleCoeff h u t (8*L) a n := by
    rw [two_mul]
    exact paired_coeff h u t (equalBlocks (8*L) a) (equalBlocks (16*L) a) n (hl n)
  unfold circleLog
  simp_rw [he]
  rw [tsum_mul_left,two_mul]

end
end PolymerGas.Thermal
