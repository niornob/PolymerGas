import PolymerGas.Cubical.TimeBlocks
import PolymerGas.Cubical.BlockSite

/-! A concrete balanced partition and adjacency across the last slice. -/
namespace PolymerGas.Cubical.TimeBlocks
noncomputable section

variable {M m : ℕ} [NeZero m]

def balanced (M m : ℕ) [NeZero m] (h : m ≤ M) : TimeBlocks M m where
  cut k := k * (M/m) + min k (M%m)
  zero := by simp
  last := by
    rw [min_eq_right (Nat.mod_lt M (NeZero.pos m)).le, Nat.div_add_mod]
  strict := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hij (Nat.div_pos h (NeZero.pos m)))
      (min_le_min_right _ hij.le)

theorem balanced_length (h : m ≤ M) (i : ℕ) :
    (balanced M m h).cut (i+1) - (balanced M m h).cut i =
      M/m + if i < M%m then 1 else 0 := by
  simp only [balanced, Nat.add_mul, one_mul]
  generalize M/m = q
  generalize M%m = r
  by_cases hi : i < r
  · rw [if_pos hi,min_eq_left hi,min_eq_left hi.le]
    omega
  · rw [if_neg hi,min_eq_right (by omega : r ≤ i+1),min_eq_right (by omega : r ≤ i)]
    omega

variable [NeZero M] (T : TimeBlocks M m)

theorem owner_eq (i : ZMod M) (a : ZMod m)
    (lo : T.cut a.val ≤ i.val) (hi : i.val < T.cut (a.val+1)) : T.owner i = a := by
  obtain ⟨hl,hu⟩ := T.bounds i
  have h := T.strict.lt_iff_lt.mp (hl.trans_lt hi)
  have k := T.strict.lt_iff_lt.mp (lo.trans_lt hu)
  exact ZMod.val_injective m (by omega)

omit [NeZero M] in
theorem start_succ (a : ZMod m) : T.start (a+1) = (T.cut (a.val+1) : ZMod M) := by
  have he : ((a.val+1 : ℕ) : ZMod m) = a+1 := by rw [Nat.cast_add_one,ZMod.natCast_zmod_val]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt a.val_lt) with h | h
  · rw [← he,start,ZMod.val_natCast_of_lt h]
  · change a.val+1 = m at h
    rw [← he,h,T.last,ZMod.natCast_self,ZMod.natCast_self,start,ZMod.val_zero,T.zero,Nat.cast_zero]

theorem owner_next (i : ZMod M) : T.owner (i+1) = T.owner i ∨ T.owner (i+1) = T.owner i+1 := by
  obtain ⟨hl,hu⟩ := T.bounds i
  have he : ((i.val+1 : ℕ) : ZMod M) = i+1 := by rw [Nat.cast_add_one,ZMod.natCast_zmod_val]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hu) with h | h
  · have hm := (T.strict.monotone (Nat.succ_le_of_lt (T.owner i).val_lt)).trans_eq T.last
    have hv : (i+1).val = i.val+1 := by rw [← he,ZMod.val_natCast_of_lt (h.trans_le hm)]
    exact .inl (T.owner_eq _ _ (by rw [hv]; omega) (by rwa [hv]))
  · right
    have hs : T.start (T.owner i + 1) = i+1 := by rw [T.start_succ,← h,he]
    rw [← hs,T.owner_start]

end
end PolymerGas.Cubical.TimeBlocks
