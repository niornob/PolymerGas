import PolymerGas.Thermal.CyclicAdjoint

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A E F : Matrix I I ℂ}

omit [Fintype I] [DecidableEq I] in
theorem cancel_scale_psd {a : ℝ} (ha : 0 < a) (h : (a • A).PosSemidef) :
    A.PosSemidef := by
  have hh := h.smul (inv_pos.mpr ha).le
  rwa [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at hh

theorem square_upper {c : ℝ} (hc : 0 < c) (hh : Aᴴ = A)
    (ha : (c • A - A*A).PosSemidef) : A ≤ c • (1 : Matrix I I ℂ) := by
  apply Matrix.le_iff.mpr
  apply cancel_scale_psd hc
  have hs := (posSemidef_conjTranspose_mul_self (c • (1 : Matrix I I ℂ) - A)).add ha
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hh,
    sub_mul,mul_sub,mul_sub,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,mul_smul_comm,
    mul_one] at hs
  rw [smul_sub]
  convert hs using 1
  abel

omit [DecidableEq I] in
theorem overlap_cross {a : ℝ} (ha : 0 < a) (he : Eᴴ = E) (hf : Fᴴ = F)
    (hi : F * F = F) (ho : E*F*E = (a*a) • E) :
    (a • (E+F) - (E*F+F*E)).PosSemidef := by
  apply cancel_scale_psd ha
  have hs := posSemidef_conjTranspose_mul_self (F*E - a • F)
  rw [conjTranspose_sub,conjTranspose_mul,he,hf,conjTranspose_smul,star_trivial,hf,
    sub_mul,mul_sub,mul_sub,← Matrix.mul_assoc,Matrix.mul_assoc E F F,hi,ho,
    mul_smul_comm,Matrix.mul_assoc E,hi,smul_mul_assoc,← Matrix.mul_assoc F,hi,
    smul_mul_assoc,mul_smul_comm,hi] at hs
  simp only [smul_sub,smul_add,smul_smul] at hs ⊢
  convert hs using 1
  abel

theorem projection_sum_bound {a : ℝ} (ha : 0 < a) (he : Eᴴ = E) (hf : Fᴴ = F)
    (hE : E * E = E) (hF : F * F = F) (ho : E*F*E = (a*a) • E) :
    E + F ≤ (1+a) • (1 : Matrix I I ℂ) := by
  apply square_upper (by positivity) (by rw [conjTranspose_add,he,hf])
  rw [add_smul,one_smul,add_mul,mul_add,mul_add,hE,hF]
  convert overlap_cross ha he hf hF ho using 1
  abel

end
end PolymerGas.Thermal
