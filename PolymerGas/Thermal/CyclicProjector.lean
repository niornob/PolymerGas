import PolymerGas.Duality.CodeProjection

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality ZMod AddChar
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {U V : Matrix I I ℂ}

theorem scaled_period (hu : U ^ N = 1) (x : ZMod N) : (stdAddChar x • U)^N = 1 := by
  rw [smul_pow,hu,← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    map_zero_eq_one,one_smul]

theorem spectral_average (U : Matrix I I ℂ) (j : ZMod N) :
    spectral U j = average N (stdAddChar (-j) • U) := by
  rw [spectral,average]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_pow,← map_nsmul_eq_pow,nsmul_eq_mul,natCast_zmod_val,mul_neg,mul_comm m]

theorem spectral_idem (hu : U ^ N = 1) (j : ZMod N) :
    spectral U j * spectral U j = spectral U j := by
  rw [spectral_average]
  exact average_idempotent _ (scaled_period hu _)

theorem spectral_range (hu : U ^ N = 1) (j : ZMod N) :
    U * spectral U j = stdAddChar j • spectral U j := by
  have hh := mul_average _ (scaled_period hu (-j))
  rw [← spectral_average,smul_mul_assoc] at hh
  conv_rhs => rw [← hh,smul_smul,← map_add_eq_mul,add_neg_cancel,map_zero_eq_one,one_smul]

theorem spectral_total (N : ℕ) [NeZero N] (U : Matrix I I ℂ) :
    ∑ j : ZMod N, spectral U j = 1 := by
  rw [show (∑ j : ZMod N, spectral U j) =
      (N : ℂ)⁻¹ • ∑ j : ZMod N, ∑ m : ZMod N, stdAddChar (-(j*m)) • U^m.val by
        simp only [spectral,Finset.smul_sum],Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single (0 : ZMod N)]
  · simp [ZMod.card,smul_smul,NeZero.ne N]
  · intro m _ hm
    have hh : ∑ j : ZMod N, stdAddChar (-(j*m)) = 0 := by
      simp_rw [mul_comm _ m,← neg_mul,Fourier.character_sum,if_neg (neg_ne_zero.mpr hm)]
    rw [hh,zero_smul]
  · simp

end
end PolymerGas.Thermal
