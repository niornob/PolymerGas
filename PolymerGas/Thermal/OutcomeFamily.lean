import PolymerGas.Thermal.InsideAlgebra
import PolymerGas.Thermal.ReadingFamily
import PolymerGas.Thermal.CyclicProjector

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality ZMod AddChar
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {U V : Matrix I I ℂ}

theorem spectral_agree {Q : Matrix I I ℂ} (hc : Commute U V) (he : U * Q = V * Q)
    (j : ZMod N) : spectral U j * Q = spectral V j * Q := by
  have hp (n : ℕ) : U^n * Q = V^n * Q := by
    induction n with
    | zero => rw [pow_zero,pow_zero]
    | succ n ih =>
      rw [pow_succ,Matrix.mul_assoc,he,← Matrix.mul_assoc,(hc.pow_left n).eq,
        Matrix.mul_assoc,ih,← Matrix.mul_assoc,pow_succ']
  simp only [spectral,smul_mul_assoc,Finset.sum_mul,hp]

theorem spectral_distinct (hu : U ^ N = 1) {j k : ZMod N} (hjk : j ≠ k) :
    spectral U j * spectral U k = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have hh : U *ᵥ (spectral U k *ᵥ Pi.single i 1) =
      stdAddChar k • (spectral U k *ᵥ Pi.single i 1) := by
    rw [mulVec_mulVec,spectral_range hu,smul_mulVec]
  rw [← mulVec_mulVec,spectral_eigen U _ _ j hh,if_neg hjk.symm,zero_smul,zero_mulVec]

variable {b : ℕ} {R : Finset I → Finset I} {Q : Op N I} {T : Fin b → Op N I}

theorem family_agreement (h : ReadingFamily R Q T) (i l : Fin b) (j : ZMod N) :
    spectral (T i) j * Q = spectral (T l) j * Q :=
  spectral_agree (h.2.1 i l) (h.2.2.1 i l) j

theorem family_support (h : ReadingFamily R Q T) :
    ∃ S : Fin b → Finset I, (∀ i, ∀ j : ZMod N, OnSites (S i) (spectral (T i) j)) ∧
      ∀ i l, i ≠ l → Disjoint (R (S i)) (R (S l)) := by
  obtain ⟨S,hs,hd⟩ := h.2.2.2
  exact ⟨S,fun i j => outcome_support (hs i) j,hd⟩

end
end PolymerGas.Thermal
