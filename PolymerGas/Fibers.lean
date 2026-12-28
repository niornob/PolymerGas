import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

/-! Counting additive fibers by translation. No choice of a linear section is needed. -/

namespace PolymerGas

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Translation relative to any one solution. -/
def fiberEquiv (f : A →+ B) (a : A) (b : B) (ha : f a = b) :
    {x : A // f x = b} ≃ f.ker where
  toFun y := ⟨y.val - a, by rw [AddMonoidHom.mem_ker, map_sub, y.property, ha, sub_self]⟩
  invFun x := ⟨x.val + a, by rw [map_add, AddMonoidHom.mem_ker.mp x.property, zero_add, ha]⟩
  left_inv y := Subtype.ext (sub_add_cancel y.val a)
  right_inv x := Subtype.ext (add_sub_cancel_right x.val a)

theorem card_fiber [Finite A] (f : A →+ B) (b : B) [Decidable (b ∈ f.range)] :
    Nat.card {x : A // f x = b} = if b ∈ f.range then Nat.card f.ker else 0 := by
  split
  · next hb =>
      obtain ⟨a, ha⟩ := hb
      exact Nat.card_congr (fiberEquiv f a b ha)
  · next hb =>
      haveI : IsEmpty {x : A // f x = b} := ⟨fun x => hb ⟨x.val, x.property⟩⟩
      simp

/-- Reduction modulo two admits no additive section. In fact no additive map
from Z/2 into Z/4 can send 1 to an odd residue. -/
theorem no_odd_lift (s : ZMod 2 →+ ZMod 4) : s 1 ≠ 1 ∧ s 1 ≠ 3 := by
  have h : s 1 + s 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  constructor <;> intro he <;> rw [he] at h <;> revert h <;> decide

example : ∀ x : ZMod 4, x + x = 2 ↔ x = 1 ∨ x = 3 := by decide
example : ∀ x : ZMod 4, x + x ≠ 1 := by decide

end PolymerGas
