import PolymerGas.Geometry.Time
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

/-! The two time permutations in the complementary spacetime incidence. -/

namespace PolymerGas.Duality

def faceTime (d M : ℕ) : ZMod M ≃ ZMod M :=
  if d % 2 = 1 then Equiv.refl _ else Equiv.neg _

def slabTime (d M : ℕ) : ZMod M ≃ ZMod M :=
  if d % 2 = 1 then Equiv.addRight (-1) else Equiv.neg _

theorem inverse_times (d M : ℕ) (i : ZMod M) :
    (faceTime d M).symm i = (if d % 2 = 1 then i else -i) ∧
    (slabTime d M).symm i = (if d % 2 = 1 then i+1 else -i) := by
  by_cases h : d % 2 = 1
  · simp only [faceTime, slabTime, if_pos h]
    refine ⟨rfl, ?_⟩
    rw [Equiv.symm_apply_eq]
    exact (add_neg_cancel_right i 1).symm
  · simp only [faceTime, slabTime, if_neg h]
    exact ⟨rfl, rfl⟩

theorem index_parity {R : Type} [CommRing R] (r s : ℕ) :
    (-1 : R)^r = (if (r+s) % 2 = 1 then -1 else 1) * (-1 : R)^s := by
  have hd : (-1 : R)^(r+s) = if (r+s) % 2 = 1 then -1 else 1 := by
    have h : r+s = (r+s)%2 + 2*((r+s)/2) := (Nat.mod_add_div _ _).symm
    conv_lhs => rw [h, pow_add, pow_mul]
    have he : (r+s)%2 = 0 ∨ (r+s)%2 = 1 := by omega
    rcases he with he | he <;> simp [he]
  rw [← hd, pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

theorem endpoint {R : Type} [CommRing R] (r s : ℕ) {M : ℕ} (i n : ZMod M) :
    timeEndpointCoeff (R := R) r i n =
      timeEndpointCoeff (R := R) s (slabTime (r+s) M n) (faceTime (r+s) M i) := by
  unfold timeEndpointCoeff
  rw [index_parity r s]
  by_cases h : (r+s)%2 = 1
  · simp only [faceTime, slabTime, if_pos h]
    change -1 * (-1 : R)^s * _ =
      _ * ((if n + -1 + 1 = i then 1 else 0) - (if n + -1 = i then 1 else 0))
    have ha : n + -1 = i ↔ i+1 = n := by rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]
    simp only [neg_add_cancel_right, ha, show n = i ↔ i = n from eq_comm]
    ring
  · simp only [faceTime, slabTime, if_neg h, one_mul]
    change _ = (-1 : R)^s * ((if -n + 1 = -i then 1 else 0) - (if -n = -i then 1 else 0))
    have ha : -n + 1 = -i ↔ i+1 = n := by
      rw [add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
        sub_neg_eq_add, add_comm]
    simp only [ha, neg_inj, show n = i ↔ i = n from eq_comm]

end PolymerGas.Duality
