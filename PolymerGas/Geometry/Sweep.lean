import PolymerGas.Geometry.JoinChain
import PolymerGas.Geometry.Prefix

/-! Sweeping the horizontal chains toward slice zero leaves the
horizontal total there and the same vertical chain on each slab. -/
namespace PolymerGas.Spacetime
open Cubical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) {M : ℕ} [NeZero M]

def swept (z : Col X (p+1) M) (i : ZMod M) : X.Col (p+1+1) :=
  (-1 : R)^(p+1).natAbs • partialSum (hor X (p+1) z) i

def sweep (z : Col X (p+1) M) : Col X (p+1+1) M :=
  levels X (p+1+1) 0 (swept X p z)

theorem swept_boundary (z : Col X (p+1) M) (hz : (product X M).boundary p z = 0)
    (i : ZMod M) :
    X.boundary (p+1) (swept X p z i) = vert X (p+1) z i - vert X (p+1) z (-1) := by
  rw [swept,map_smul,partial_map]
  simp only [cycle_hor X p z hz]
  rw [partial_smul ((-1 : R)^(p+1).natAbs)
    (fun n => vert X (p+1) z n - vert X (p+1) z (n-1)) i,
    partial_back (vert X (p+1) z),smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem swept_difference (z : Col X (p+1) M) (i : ZMod M) :
    (-1 : R)^(p+1+1).natAbs • (swept X p z (i-1) - swept X p z i) =
      hor X (p+1) z i - (if i = 0 then collapse X (p+1) z else 0) := by
  rw [time_parity R p,neg_smul,← smul_neg,neg_sub,swept,swept,← smul_sub,
    smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,partial_step]
  rfl

theorem sweep_boundary (z : Col X (p+1) M) (hz : (product X M).boundary p z = 0) :
    (product X M).boundary (p+1) (sweep X p z) =
      z - joinChain X (p+1) M (collapse X (p+1) z) (vert X (p+1) z (-1)) := by
  apply col_ext X (p+1) M
  · intro i
    rw [boundary_hor]
    change X.boundary (p+1+1) 0 + (-1 : R)^(p+1+1).natAbs •
        (swept X p z (i-1) - swept X p z i) = _
    rw [map_zero, zero_add, swept_difference]
    rfl
  · intro i
    rw [boundary_vert]
    exact swept_boundary X p z hz i

end
end PolymerGas.Spacetime
