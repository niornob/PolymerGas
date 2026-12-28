import PolymerGas.Thermal.LocalRange
import PolymerGas.Duality.FourierBasis

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I] (U : Finset I)

def quditSplit (N : ℕ) (U : Finset I) :
    (I → ZMod N) ≃ (U → ZMod N) × ({i // i ∉ U} → ZMod N) :=
  Equiv.piEquivPiSubtypeProd (· ∈ U) (fun _ => ZMod N)

theorem split_character (j : I → ZMod N) :
    productKet (quditSplit N U) (wave (quditSplit N U j).1) (wave (quditSplit N U j).2) =
      wave j := by
  funext x
  simp only [productKet,wave,← AddChar.map_add_eq_mul,← neg_add]
  apply congrArg (fun a => ZMod.stdAddChar (-a))
  unfold dotProduct
  convert (Fintype.sum_subtype_add_sum_subtype (p := (· ∈ U)) (fun i => x i * j i)) using 2
  · congr 1
    exact Finset.ext fun i => by simp

omit [NeZero N] in
theorem split_single (j : I → ZMod N) :
    productKet (quditSplit N U) (Pi.single (quditSplit N U j).1 1)
      (Pi.single (quditSplit N U j).2 1) = Pi.single j 1 := by
  funext x
  have he : x = j ↔ (quditSplit N U x).1 = (quditSplit N U j).1 ∧
      (quditSplit N U x).2 = (quditSplit N U j).2 :=
    (quditSplit N U).injective.eq_iff.symm.trans Prod.ext_iff
  simp only [productKet,Pi.single_apply,he]
  split_ifs <;> simp_all

theorem unit_wave (j : I → ZMod N) :
    star (unitScale N I • wave j) ⬝ᵥ (unitScale N I • wave j) = 1 := by
  have h := congrArg (fun M : Op N I => M j j)
    (rows_right (Equiv.refl (I → ZMod N)))
  simp only [Matrix.mul_apply,one_apply_eq,conjTranspose_apply,fourierRows,of_apply,
    Equiv.refl_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply,Pi.smul_apply,smul_eq_mul,StarMul.star_mul,wave,unitScale_star,
    phase_star,neg_neg,dotProduct_comm i]
  ring

end
end PolymerGas.Thermal
