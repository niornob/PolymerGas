import PolymerGas.Point.LayerSource
import PolymerGas.Point.Edge

/-! The one-step transfer matrix as a sum over a star assignment and marked source insertions. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (t : ℂ)
    (J : X.cell (0:ℤ) → ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

theorem shift_layer {I : Type} [Fintype I] [DecidableEq I] (t : ℂ)
    (g : I → ZMod N → ℂ) (d y : I → ZMod N) :
    (∏ i, Wperp 0 t (g i) (d i + (-1 : ZMod N)^(0+1) * y i)) =
      ∑ a : I → Insertion N, if exponent a - d = -y then sourceWeight t g a else 0 := by
  simp_rw [shift_insertions]
  rw [Fintype.prod_sum (fun i a => if -power a - d i = -y i then amplitude t (g i) a else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · next h =>
      exact Finset.prod_congr rfl fun i _ => if_pos (congrFun h i)
  · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

abbrev Layer (X : Cellular (ZMod N)) :=
  X.Col 0 × (X.cell ((0:ℤ)+1) → Insertion N) × (X.cell ((0:ℤ)+1) → Insertion N)

def jump (u : Layer X) := exponent u.2.1 - X.d 0 u.1

def layerWeight (u : Layer X) (s : X.Col ((0:ℤ)+1)) :=
  (∏ c, Wpar t (K c) (X.d ((0:ℤ)+1) s c)) *
    (sourceWeight t f u.2.2 * stdAddChar (s ⬝ᵥ exponent u.2.2)) *
    ((∏ a, Vperp t (J a) (u.1 a)) * sourceWeight t g u.2.1)

theorem layer_sum (s r : X.Col ((0:ℤ)+1)) :
    transfer X 0 t J K g f s r =
      ∑ u : Layer X, if s - r = jump X u then layerWeight X t J K g f u s else 0 := by
  rw [transfer_apply,horizontal,clock_layer,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [vertical,shift_layer,← mul_assoc,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [neg_sub]
  by_cases he : exponent a - X.d 0 n = s - r
  · erw [if_pos he]
    simp only [jump,layerWeight,he,if_true,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_assoc]
    rfl
  · erw [if_neg he]
    simp only [jump,if_neg (Ne.symm he),mul_zero,Finset.sum_const_zero]

end
end PolymerGas.Point
