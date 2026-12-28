import PolymerGas.Thermal.CyclicProjector

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality ZMod AddChar
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {U V : Matrix I I ℂ}

theorem exchange_power (hw : U * V = stdAddChar (1 : ZMod N) • (V * U)) (n : ℕ) :
    U * V^n = stdAddChar (n : ZMod N) • (V^n * U) := by
  induction n with
  | zero => simp [map_zero_eq_one]
  | succ n ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,smul_mul_assoc,Matrix.mul_assoc,hw,mul_smul_comm,
      smul_smul,← map_add_eq_mul,Nat.cast_succ,Matrix.mul_assoc]

theorem spectral_displaces (hu : U ^ N = 1)
    (hw : U * V = stdAddChar (1 : ZMod N) • (V * U)) (j m : ZMod N) (hm : m ≠ 0) :
    spectral U j * V^m.val * spectral U j = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.mul_assoc,← mulVec_mulVec,zero_mulVec]
  have hh : U *ᵥ ((V^m.val * spectral U j) *ᵥ Pi.single i 1) =
      stdAddChar (m+j) • ((V^m.val * spectral U j) *ᵥ Pi.single i 1) := by
    rw [mulVec_mulVec,← Matrix.mul_assoc,exchange_power hw,natCast_zmod_val,
      smul_mul_assoc,Matrix.mul_assoc,spectral_range hu,mul_smul_comm,smul_smul,
      ← map_add_eq_mul,smul_mulVec]
  rw [spectral_eigen U _ _ j hh,if_neg (by simpa using hm : m+j ≠ j),zero_smul]

/-- Compression of any complementary outcome is independent of its label.
Only the period of the first observable is needed for this identity. -/
theorem weyl_overlap (hu : U ^ N = 1)
    (hw : U * V = stdAddChar (1 : ZMod N) • (V * U)) (j k : ZMod N) :
    spectral U j * spectral V k * spectral U j = (N:ℂ)⁻¹ • spectral U j := by
  conv_lhs => lhs; rhs; unfold spectral
  rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_eq_single (0 : ZMod N)]
  · simp [map_zero_eq_one,spectral_idem hu]
  · intro m _ hm
    rw [mul_smul_comm,smul_mul_assoc,spectral_displaces hu hw j m hm,smul_zero]
  · simp

end
end PolymerGas.Thermal
