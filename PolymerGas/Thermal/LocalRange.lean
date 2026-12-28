import PolymerGas.Pressure.Disjoint

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open scoped Kronecker

variable {I A B : Type} (e : I ≃ A × B)

def productKet (v : A → ℂ) (w : B → ℂ) (x : I) := v (e x).1 * w (e x).2

variable [Fintype I] [Fintype A] [Fintype B] [DecidableEq B] (v : A → ℂ)

def localPin : Matrix I I ℂ :=
  (vecMulVec v (star v) ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e

omit [Fintype I] [Fintype A] [Fintype B] in
theorem localPin_adjoint : (localPin e v)ᴴ = localPin e v := by
  rw [localPin,conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one,
    conjTranspose_vecMulVec,star_star]

theorem localPin_idem (hv : star v ⬝ᵥ v = 1) :
    localPin e v * localPin e v = localPin e v := by
  rw [localPin,submatrix_mul_equiv,← mul_kronecker_mul,one_mul,
    vecMulVec_mul_vecMulVec,hv,one_smul]

omit [Fintype I] [Fintype B] in
theorem localPin_ne [Nonempty B] (hv : star v ⬝ᵥ v = 1) : localPin e v ≠ 0 := by
  have hn : v ≠ 0 := by
    intro he
    simp [he] at hv
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  obtain ⟨b⟩ := ‹Nonempty B›
  intro he
  have hc := congrArg (fun M : Matrix I I ℂ => M (e.symm (a,b)) (e.symm (a,b))) he
  change v a ≠ 0 at ha
  simp [localPin,kroneckerMap,vecMulVec,ha] at hc

omit [Fintype A] [Fintype B] in
theorem localPin_sub {M : Matrix I I ℂ}
    (hm : ∀ b : B, M *ᵥ productKet e v (Pi.single b 1) = productKet e v (Pi.single b 1)) :
    M * localPin e v = localPin e v := by
  have hc (y : I) : (localPin e v).col y =
      star (v (e y).1) • productKet e v (Pi.single (e y).2 1) := by
    funext x
    simp only [col_apply,localPin,submatrix_apply,kroneckerMap_apply,vecMulVec_apply,
      Pi.star_apply,Pi.smul_apply,smul_eq_mul,productKet,one_apply,Pi.single_apply]
    ring
  ext x y
  change (M *ᵥ (localPin e v).col y) x = (localPin e v).col y x
  rw [hc,mulVec_smul,hm]

end
end PolymerGas.Thermal
