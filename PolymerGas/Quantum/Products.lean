import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic

namespace PolymerGas.Quantum

open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N : ℕ} [NeZero N]

/-- Multiply the indicated powers in one enumeration of the cells. For an additive
representation, word_eq identifies the product with the image of the sum. -/
noncomputable def word (G : I → Matrix J J ℂ) (c : I → ZMod N) : Matrix J J ℂ :=
  (Finset.univ.toList.map fun i => G i ^ (c i).val).prod

theorem word_eq (F : (I → ZMod N) → Matrix J J ℂ)
    (h0 : F 0 = 1) (ha : ∀ a b, F (a + b) = F a * F b)
    (c : I → ZMod N) :
    word (fun i => F (Pi.single i 1)) c = F c := by
  classical
  unfold word
  have hpow (i : I) (n : ℕ) :
      F (Pi.single i 1) ^ n = F (Pi.single i (n : ZMod N)) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [pow_succ, ih, ← ha]
      congr 1
      ext j
      by_cases h : j = i <;> simp [Pi.single_apply, h]
  let L : List I := Finset.univ.toList
  have hprod (xs : List I) :
      (xs.map fun i => F (Pi.single i ((c i).val : ZMod N))).prod =
        F ((xs.map fun i => Pi.single i ((c i).val : ZMod N)).sum) := by
    induction xs with
    | nil => simp [h0]
    | cons i xs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, ← ha]
  rw [show (L.map fun i => F (Pi.single i 1) ^ (c i).val).prod =
      (L.map fun i => F (Pi.single i ((c i).val : ZMod N))).prod by
        congr 1
        apply List.map_congr_left
        intro i hi
        exact hpow i (c i).val]
  rw [hprod]
  congr 1
  ext i
  simp [L]

omit [DecidableEq I] [NeZero N] in
theorem word_fixed (G : I → Matrix J J ℂ) (c : I → ZMod N) (v : J → ℂ)
    (hv : ∀ i, G i *ᵥ v = v) : word G c *ᵥ v = v := by
  classical
  unfold word
  have hp (i : I) (n : ℕ) : G i ^ n *ᵥ v = v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hv i, ih]
  have hlist (xs : List (Matrix J J ℂ))
      (hx : ∀ x ∈ xs, x *ᵥ v = v) : xs.prod *ᵥ v = v := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.prod_cons]
      rw [← Matrix.mulVec_mulVec]
      rw [ih (fun y hy => hx y (by simp [hy]))]
      exact hx x (by simp)
  exact hlist _ (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact hp i _)

end PolymerGas.Quantum
