import PolymerGas.Thermal.LocalBlock
import PolymerGas.Thermal.InsideLift
import PolymerGas.Thermal.LocalEigen

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum
variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset I) (U : Op N I)

/-- An actual tensor factorization in the physical configuration basis. -/
def OnSites (S : Finset I) (U : Op N I) :=
  ∃ T : Op N S, U = insideLift (quditSplit N S) T

theorem product_eigen_support
    (B : (I → ZMod N) → (I → ZMod N) → ℂ)
    (C : (S → ZMod N) → (S → ZMod N) → ℂ)
    (D : ({i // i ∉ S} → ZMod N) → ({i // i ∉ S} → ZMod N) → ℂ)
    (hs : ∀ j, productKet (quditSplit N S) (C (quditSplit N S j).1)
      (D (quditSplit N S j).2) = B j)
    (hd : D 0 0 = 1)
    (hext : ∀ A : Op N I, (∀ j, U *ᵥ B j = A *ᵥ B j) → U = A)
    (hl : LocalEigen S B U) : OnSites S U := by
  obtain ⟨f,hf,hloc⟩ := hl
  have hact (x) : U *ᵥ B x = f x • B x := by
    convert hf x using 2
  let e := quditSplit N S
  let T := localBlock e U (D 0) 0
  have ht (j) : T *ᵥ C (e j).1 = f j • C (e j).1 := by
    let k := e.symm ((e j).1,0)
    have hk : e k = ((e j).1,0) := e.apply_symm_apply _
    have he : f k = f j := hloc _ _ fun i hi =>
      congrArg (fun z => z.1 ⟨i,hi⟩) hk
    apply localBlock_eigen e U _ _ _ hd
    have ha : productKet e (C (e k).1) (D (e k).2) = B k := hs k
    rw [hk] at ha
    rw [ha,← he]
    exact hact k
  refine ⟨T,hext _ ?_⟩
  intro j
  refine (hact j).trans ?_
  rw [← hs j,insideLift_ket]
  erw [ht j]
  funext i
  simp only [e,productKet,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem wave_support (hl : LocalEigen S wave U) : OnSites S U :=
  product_eigen_support S U wave wave wave (split_character S)
    (by simp [wave,AddChar.map_zero_eq_one]) (fun _ h => wave_ext h) hl

theorem basis_support (hl : LocalEigen S (fun x => Pi.single x 1) U) : OnSites S U :=
  product_eigen_support S U (fun x => Pi.single x 1) (fun x => Pi.single x 1)
    (fun x => Pi.single x 1) (split_single S) (by simp)
    (fun _ h => Matrix.ext_of_mulVec_single h) hl

end
end PolymerGas.Thermal
