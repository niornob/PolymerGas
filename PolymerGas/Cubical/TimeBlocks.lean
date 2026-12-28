import PolymerGas.Cubical.Segment
import Mathlib.Data.Nat.Find

/-! Block boundaries indexed from time zero. Consecutive cuts determine
the fine slices uniquely, including when a run crosses the periodic seam. -/
namespace PolymerGas.Cubical
noncomputable section

structure TimeBlocks (M m : ℕ) where
  cut : ℕ → ℕ
  zero : cut 0 = 0
  last : cut m = M
  strict : StrictMono cut

namespace TimeBlocks
variable {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m)

omit [NeZero m] in
theorem slice_exists (i : ZMod M) :
    ∃ b : ZMod m, T.cut b.val ≤ i.val ∧ i.val < T.cut (b.val+1) := by
  have he : ∃ n, i.val < T.cut n := ⟨m,by rw [T.last]; exact i.val_lt⟩
  have hn := Nat.find_spec he
  have hm := Nat.find_min' he (show i.val < T.cut m by rw [T.last]; exact i.val_lt)
  have hp : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,T.zero] at hn
    omega
  have hl := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  refine ⟨((Nat.find he - 1 : ℕ) : ZMod m),?_⟩
  rw [ZMod.val_natCast_of_lt (by omega : Nat.find he - 1 < m), Nat.sub_add_cancel (by omega)]
  exact ⟨le_of_not_gt hl,hn⟩

def owner (i : ZMod M) : ZMod m := (T.slice_exists i).choose

omit [NeZero m] in
theorem bounds (i : ZMod M) :
    T.cut (T.owner i).val ≤ i.val ∧ i.val < T.cut ((T.owner i).val+1) :=
  (T.slice_exists i).choose_spec

def start (a : ZMod m) : ZMod M := T.cut a.val

omit [NeZero M] in
theorem start_val (a : ZMod m) : (T.start a).val = T.cut a.val := by
  unfold start
  apply ZMod.val_natCast_of_lt
  exact (T.strict a.val_lt).trans_eq T.last

theorem owner_lt (i : ZMod M) (a : ZMod m) :
    (T.owner i).val < a.val ↔ i.val < (T.start a).val := by
  rw [T.start_val]
  obtain ⟨lo,hi⟩ := T.bounds i
  constructor
  · intro h
    exact hi.trans_le (T.strict.monotone h)
  · intro h
    exact T.strict.lt_iff_lt.mp (lo.trans_lt h)

theorem owner_start (a : ZMod m) : T.owner (T.start a) = a := by
  obtain ⟨hl,hu⟩ := T.bounds (T.start a)
  rw [T.start_val] at hl hu
  have h := T.strict.le_iff_le.mp hl
  have k := T.strict.lt_iff_lt.mp hu
  exact ZMod.val_injective m (by omega)

theorem gap (x a : ZMod M) :
    (x-a).val = if a.val ≤ x.val then x.val - a.val else M - (a.val - x.val) := by
  split
  · next h => exact ZMod.val_sub h
  · next h =>
    have hn : a-x ≠ 0 := sub_ne_zero.mpr (fun e => h (le_of_eq (congrArg ZMod.val e)))
    rw [← neg_sub a x, ZMod.neg_val, if_neg hn, ZMod.val_sub (le_of_not_ge h)]

theorem cyclic_between (x a b : ZMod M) :
    (x-a).val < (b-a).val ↔
      (¬ x.val < a.val ∧ x.val < b.val) ∨
      (b.val < a.val ∧ (¬ x.val < a.val ∨ x.val < b.val)) := by
  rw [gap,gap]
  have := a.val_lt
  have := b.val_lt
  have := x.val_lt
  split_ifs <;> omega

def expand (I : Segment m) : Segment M :=
  ⟨T.start I.start, (T.start (I.start + I.width) - T.start I.start).val, ZMod.val_lt _⟩

theorem expand_edge (I : Segment m) (i : ZMod M) :
    (T.expand I).edge i ↔ I.edge (T.owner i) := by
  change (i-T.start I.start).val < (T.start (I.start + I.width) - T.start I.start).val ↔
    (T.owner i - I.start).val < I.width
  have h := cyclic_between (T.owner i) I.start (I.start + I.width)
  rw [offset_cast _ _ I.short] at h
  rw [cyclic_between,h, T.owner_lt, T.owner_lt, T.start_val, T.start_val,
    T.strict.lt_iff_lt]

end TimeBlocks
end
end PolymerGas.Cubical
