import PolymerGas.Activity.Duration

namespace PolymerGas.Thermal
open Cubical Activity
noncomputable section

variable {M m n : ℕ} [NeZero m]

omit [NeZero m] in
theorem next_division (M m : ℕ) (hm : 0 < m) :
    ((M+1)/m = M/m ∧ (M+1)%m = M%m + 1) ∨
    ((M+1)/m = M/m + 1 ∧ (M+1)%m = 0 ∧ M%m + 1 = m) := by
  have h := Nat.mod_add_div M m
  have h' := Nat.mod_add_div (M+1) m
  have hl := Nat.mod_lt M hm
  have hl' := Nat.mod_lt (M+1) hm
  have hlo : M/m ≤ (M+1)/m := Nat.div_le_div_right (by omega)
  by_cases he : (M+1)/m = M/m
  · rw [he] at h'
    exact .inl ⟨he,by omega⟩
  have hu := Nat.mul_le_mul_left m (show M/m + 1 ≤ (M+1)/m by omega)
  rw [Nat.mul_succ] at hu
  have hu' : (M+1)/m = M/m + 1 := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [Nat.mul_succ]
    omega
  exact .inr ⟨hu',by omega⟩

theorem refined_width (h : m ≤ M) (i : ℕ) (hi : i < m) :
    width (M+1) m i = width M m (if i = 0 then m-1 else i-1) +
      (if i = 0 then 1 else 0) := by
  have hm := NeZero.pos m
  have hw (a : ℕ) (ha : m ≤ a) (b : ℕ) :
      width a m b = a/m + if b < a%m then 1 else 0 :=
    TimeBlocks.balanced_length ha b
  rw [hw _ (by omega),hw _ h]
  have hl := Nat.mod_lt M hm
  rcases next_division M m hm with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩ <;>
    split_ifs <;> omega

theorem first_pair (h : m ≤ n+1) :
    (0 : ZMod (n+2)) ∈ slices (n+2) (0 : ZMod m) ∧
    (1 : ZMod (n+2)) ∈ slices (n+2) (0 : ZMod m) := by
  haveI : Fact (1 < n+2) := ⟨by omega⟩
  have hw := refined_width h 0 (NeZero.pos m)
  have hp := Nat.div_pos h (NeZero.pos m)
  have he := width_eq h (m-1)
  have hz (a : ℕ) : cut a m 0 = 0 := by simp [cut]
  have hw' : cut (n+2) m 1 = width (n+1) m (m-1) + 1 := by
    simpa only [show width (n+1+1) m 0 = cut (n+2) m 1 by rw [width,hz,Nat.sub_zero],
      if_true] using hw
  have hh : 1 < cut (n+2) m 1 := by omega
  simp only [mem_slices,ZMod.val_zero,ZMod.val_one,hz,zero_add]
  exact ⟨⟨le_rfl,lt_trans zero_lt_one hh⟩,⟨Nat.zero_le _,hh⟩⟩

end
end PolymerGas.Thermal
