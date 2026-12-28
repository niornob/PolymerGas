import PolymerGas.Activity.Blocks
import Mathlib.Data.Finset.Card

/-! The indexing seam joins the last block to the first, also when m = 1. -/

namespace PolymerGas.Activity
noncomputable section

variable {M m : ℕ} [NeZero M] [NeZero m]

open Cubical.TimeBlocks

def slices (M : ℕ) [NeZero M] (b : ZMod m) : Finset (ZMod M) :=
  Finset.univ.filter fun x => cut M m b.val ≤ x.val ∧ x.val < cut M m (b.val+1)

omit [NeZero m] in
theorem mem_slices (x : ZMod M) (b : ZMod m) :
    x ∈ slices M b ↔ cut M m b.val ≤ x.val ∧ x.val < cut M m (b.val+1) := by
  simp [slices]

theorem slices_owner (hM : m ≤ M) (x : ZMod M) (b : ZMod m) :
    x ∈ slices M b ↔ (balanced M m hM).owner x = b := by
  rw [mem_slices]
  constructor
  · exact fun h => (balanced M m hM).owner_eq x b h.1 h.2
  · rintro rfl
    exact (balanced M m hM).bounds x

theorem cut_le_end (M : ℕ) (b : ZMod m) : cut M m (b.val+1) ≤ M := by
  have h : Monotone (cut M m) := fun _ _ h =>
    Nat.add_le_add (Nat.mul_le_mul_right _ h) (min_le_min_right _ h)
  refine (h b.val_lt).trans_eq ?_
  rw [cut, min_eq_right (Nat.mod_lt M (NeZero.pos m)).le, Nat.div_add_mod]

theorem slices_card (M : ℕ) [NeZero M] (b : ZMod m) :
    (slices M b).card = width M m b.val := by
  rw [width, ← Nat.card_Ico]
  apply Finset.card_bij (fun x _ => x.val)
  · exact fun x hx => Finset.mem_Ico.mpr ((mem_slices x b).mp hx)
  · intro x _ y _ h
    simpa using congrArg (fun n : ℕ => (n : ZMod M)) h
  · intro n hn
    have hh := Finset.mem_Ico.mp hn
    have h := ZMod.val_natCast_of_lt (hh.2.trans_le (cut_le_end M b))
    exact ⟨n, by rw [mem_slices,h]; exact hh, h⟩

theorem slices_duration {β τ : ℝ} (ht : 0 < τ) (hb : τ ≤ β)
    (hm : m = ⌊β / τ⌋₊) (hM : m ≤ M) (b : ZMod m) :
    τ/2 ≤ ∑ _ ∈ slices M b, β/M ∧ (∑ _ ∈ slices M b, β/M) < 2*τ := by
  simp only [Finset.sum_const, nsmul_eq_mul, slices_card]
  subst m
  exact block_duration ht hb hM b.val

end
end PolymerGas.Activity
