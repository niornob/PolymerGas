import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PolymerGas

variable {R : Type*} [CommRing R]

/-- The signed endpoint coefficient for the product-time interval. -/
def timeEndpointCoeff {M : ℕ} (p : ℕ) (i n : ZMod M) : R :=
  (-1 : R) ^ p * ((if i + 1 = n then 1 else 0) - (if i = n then 1 else 0))

theorem timeEndpointCoeff_mod_one (p : ℕ) (i n : ZMod 1) :
  timeEndpointCoeff (R := R) p i n = 0 := by
  simp [timeEndpointCoeff, show (1 : ZMod 1) = 0 by decide]

/-- Summing the endpoint incidence over all target vertices cancels. -/
theorem sum_timeEndpointCoeff (M : ℕ) [NeZero M] (p : ℕ) (i : ZMod M) :
    ∑ n : ZMod M, timeEndpointCoeff (R := R) p i n = 0 := by
  simp only [timeEndpointCoeff]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

section Checks

-- For M = 2, the two orientations give the two parity vectors.
example :
    timeEndpointCoeff (R := ZMod 2) 0 (0 : ZMod 2) =
      (fun n => if n = 1 then 1 else if n = 0 then -1 else 0) := by decide

example :
    timeEndpointCoeff (R := ZMod 2) 1 (0 : ZMod 2) =
      (fun n => if n = 0 then 1 else if n = 1 then -1 else 0) := by decide

example :
    timeEndpointCoeff (R := ZMod 3) 0 (0 : ZMod 2) =
      (fun n => if n = 1 then 1 else if n = 0 then -1 else 0) := by decide

example :
    timeEndpointCoeff (R := ZMod 3) 1 (0 : ZMod 2) =
      (fun n => if n = 0 then 1 else if n = 1 then -1 else 0) := by decide

example :
    timeEndpointCoeff (R := ZMod 4) 0 (0 : ZMod 2) =
      (fun n => if n = 1 then 1 else if n = 0 then -1 else 0) := by decide

example :
    timeEndpointCoeff (R := ZMod 4) 1 (0 : ZMod 2) =
      (fun n => if n = 0 then 1 else if n = 1 then -1 else 0) := by decide

example :
    timeEndpointCoeff (R := ZMod 3) 0 (0 : ZMod 3) =
      (fun n => if n = 1 then 1 else if n = 0 then -1 else 0) := by decide

end Checks

end PolymerGas
