import PolymerGas.Percolation.Binary
import PolymerGas.Percolation.Crossing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-! Least significant bit first. This includes the unique zero-bit code. -/
namespace PolymerGas.Percolation

theorem binaryCode_succ {r : ℕ} (x : Fin (r+1) → Bool) :
    binaryCode x = (if x 0 then 1 else 0) + 2 * binaryCode (fun i : Fin r => x i.succ) := by
  unfold binaryCode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i.succ = true <;> simp [hx, mul_comm]

theorem binaryCode_lt {r : ℕ} (x : Fin r → Bool) : binaryCode x < 2^r := by
  induction r with
  | zero => simp [binaryCode]
  | succ r ih =>
    rw [binaryCode_succ, pow_succ]
    have h := ih (fun i : Fin r => x i.succ)
    split <;> omega

theorem binaryCode_injective (r : ℕ) : Function.Injective (@binaryCode r) := by
  induction r with
  | zero => exact fun x y _ => Subsingleton.elim x y
  | succ r ih =>
    intro x y h
    rw [binaryCode_succ, binaryCode_succ] at h
    have he : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h ⊢ <;> omega
    rw [he] at h
    have ht : (fun i : Fin r => x i.succ) = (fun i : Fin r => y i.succ) :=
      ih (by omega)
    funext i
    exact Fin.cases he (fun j => congrFun ht j) i

noncomputable def binaryEquiv (r : ℕ) : (Fin r → Bool) ≃ Fin (2^r) :=
  Equiv.ofBijective (fun x => ⟨binaryCode x,binaryCode_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => binaryCode_injective r (congrArg Fin.val h), by simp⟩)

theorem binary_count (r cut : ℕ) (hc : cut ≤ 2^r) :
    (Finset.univ.filter (fun x : Fin r → Bool => binaryCode x < cut)).card = cut := by
  let e : {x : Fin r → Bool // binaryCode x < cut} ≃ Fin cut :=
    { toFun := fun x => ⟨binaryCode x.val,x.property⟩
      invFun := fun i =>
        let y := (binaryEquiv r).symm ⟨i.val,lt_of_lt_of_le i.isLt hc⟩
        ⟨y, by
          have h : binaryCode y = i.val := congrArg Fin.val
            ((binaryEquiv r).apply_symm_apply ⟨i.val,lt_of_lt_of_le i.isLt hc⟩)
          exact h ▸ i.isLt⟩
      left_inv := fun x => Subtype.ext ((binaryEquiv r).symm_apply_apply x.val)
      right_inv := fun i => Fin.ext (congrArg (@Fin.val (2^r))
        ((binaryEquiv r).apply_symm_apply ⟨i.val,lt_of_lt_of_le i.isLt hc⟩)) }
  simpa [Fintype.card_subtype] using Fintype.card_congr e

theorem binary_crossing {r : ℕ} (j : Fin r) (cut : ℕ) :
    (crossing binaryCode (bitFlip j) cut).card ≤ 2 * 2^j.val :=
  crossing_card _ _ _ _ (binaryCode_injective r)
    (fun x => ⟨binaryCode_bitFlip_le j x, binaryCode_le_bitFlip_add j x⟩)

end PolymerGas.Percolation
