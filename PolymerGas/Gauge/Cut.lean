import PolymerGas.Geometry.Kunneth

/-! Cut a product cycle at zero and m. Place the horizontal interface
at zero in the first piece and the horizontal interface at m in the second. -/
namespace PolymerGas.Gauge
open Spacetime Cubical
noncomputable section

variable {L : ℕ} [NeZero L]

theorem pred_val (i : ZMod L) (hi : i ≠ 0) : (i-1).val + 1 = i.val := by
  have hp := mt (ZMod.val_eq_zero i).mp hi
  have he : ((i.val-1 : ℕ) : ZMod L) = i-1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [← he, ZMod.val_natCast_of_lt (by have := i.val_lt; omega)]
  omega

theorem last_val (m : ZMod L) : m.val ≤ (-1 : ZMod L).val := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rw [ZMod.val_neg_one]; exact Nat.le_of_lt_succ m.val_lt

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ)
    (m : ZMod L) (hm : m ≠ 0)

def atSlice (a : X.Col (p+1)) : Col X p L :=
  levels X p (fun i => if i = m then a else 0) 0

def firstPiece (z : Col X (p+1) L) : Col X (p+1) L :=
  levels X (p+1) (fun i => if i.val < m.val then hor X (p+1) z i else 0)
    (fun i => if i.val < m.val then vert X (p+1) z i else 0)

omit [NeZero L] in
theorem slice_hor (a : X.Col (p+1)) (i : ZMod L) :
    hor X p (atSlice X p m a) i = if i = m then a else 0 := rfl

omit [NeZero L] in
theorem slice_vert (a : X.Col (p+1)) (i : ZMod L) :
    vert X p (atSlice X p m a) i = 0 := rfl

omit [NeZero L] in
theorem first_hor (z : Col X (p+1) L) (i : ZMod L) :
    hor X (p+1) (firstPiece X p m z) i = if i.val < m.val then hor X (p+1) z i else 0 := rfl

omit [NeZero L] in
theorem first_vert (z : Col X (p+1) L) (i : ZMod L) :
    vert X (p+1) (firstPiece X p m z) i = if i.val < m.val then vert X (p+1) z i else 0 := rfl

def seam (a b : X.Col (p+1)) : Col X p L :=
  (-1 : R)^(p+1).natAbs • (atSlice X p m b - atSlice X p (0 : ZMod L) a)

omit [NeZero L] in
theorem seam_hor (a b : X.Col (p+1)) (i : ZMod L) :
    hor X p (seam X p m a b) i =
      (-1 : R)^(p+1).natAbs • ((if i = m then b else 0) - (if i = 0 then a else 0)) := rfl

include hm in
theorem cut_boundary (z : Col X (p+1) L) (hz : (product X L).boundary p z = 0) :
    (product X L).boundary p (firstPiece X p m z) =
      seam X p m (vert X (p+1) z (-1)) (vert X (p+1) z (m-1)) := by
  apply col_ext X p L
  · intro i
    rw [boundary_hor, first_hor, first_vert, first_vert, seam_hor]
    have hm' := mt (ZMod.val_eq_zero m).mp hm
    by_cases h : i = 0
    · subst i
      rw [if_neg (Ne.symm hm), if_pos rfl, zero_sub, if_neg (not_lt.mpr (last_val m)),
        ZMod.val_zero, if_pos (show 0 < m.val by omega), if_pos (show 0 < m.val by omega),
        cycle_hor X p z hz, zero_sub, ← smul_add]
      congr 1
      abel
    have hi := pred_val i h
    by_cases e : i = m
    · subst i
      rw [if_neg h, if_pos rfl, if_neg (lt_irrefl _), if_pos (by omega), if_neg (lt_irrefl _), map_zero, zero_add]
    · have hne : i.val ≠ m.val := fun h' => e (by
        simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod L)) h')
      rw [if_neg e, if_neg h]
      by_cases hl : i.val < m.val
      · rw [if_pos hl, if_pos (by omega), if_pos hl, cycle_hor X p z hz, ← smul_add]
        congr 1
        abel
      · rw [if_neg hl, if_neg (by omega), if_neg hl, map_zero, zero_add]
  · intro i
    rw [boundary_vert, first_vert]
    change _ = (-1 : R)^(p+1).natAbs • ((0 : X.Col p) - 0)
    rw [sub_self, smul_zero]
    split
    · exact cycle_vert X p z hz _
    · exact map_zero _

end
end PolymerGas.Gauge
