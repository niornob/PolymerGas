import PolymerGas.Activity.Partition
import Mathlib.Tactic.Abel

/-! The horizontal update at i may compare the vertical label to the
next label (dual cells) or to the previous label (primal cells). -/

namespace PolymerGas.Activity
noncomputable section

variable {M m N : ℕ} [NeZero M] [NeZero m]

def step (forward : Bool) (x : ZMod M → ZMod N) (i : ZMod M) :=
  if forward then x (i+1) - x i else x i - x (i-1)

omit [NeZero M] in
theorem step_next (d : Bool) (x : ZMod M → ZMod N) (i : ZMod M) :
    step d x (if d then i else i+1) = x (i+1) - x i := by
  cases d <;> simp [step]

theorem same_updates {d : Bool} {x y : ZMod M → ZMod N} (h : step d x = step d y)
    (i : ZMod M) : x i = x 0 + (y i - y 0) := by
  have aux (n : ℕ) : x n = x 0 + (y n - y 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := congrFun h (if d then (n : ZMod M) else n+1)
      rw [step_next, step_next] at he
      rw [Nat.cast_succ]
      rw [sub_eq_iff_eq_add.mp he, ih]
      abel
  simpa using aux i.val

theorem block_constant {d : Bool} {x : ZMod M → ZMod N} {b : ZMod m}
    (h : ∀ i ∈ slices M b, step d x i = 0) (i : ZMod M) (hi : i ∈ slices M b) :
    x i = x (cut M m b.val : ℕ) := by
  have aux (n : ℕ) (hl : cut M m b.val ≤ n) (hu : n < cut M m (b.val+1)) :
      x n = x (cut M m b.val : ℕ) := by
    induction n, hl using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hm (r : ℕ) (hr : cut M m b.val ≤ r) (hr' : r < cut M m (b.val+1)) :
          (r : ZMod M) ∈ slices M b := by
        rw [mem_slices, ZMod.val_natCast_of_lt (hr'.trans_le (cut_le_end M b))]
        exact ⟨hr,hr'⟩
      have hh := h (if d then (n : ZMod M) else n+1) (by
        split
        · exact hm n hn (by omega)
        · rw [← Nat.cast_succ]
          exact hm (n+1) (by omega) hu)
      rw [step_next, sub_eq_zero] at hh
      rw [Nat.cast_succ, hh]
      exact ih (by omega)
  obtain ⟨hl,hu⟩ := (mem_slices i b).mp hi
  simpa using aux i.val hl hu

/-- R records the nonempty blocks outside the incident set D. -/
def Matches (d : Bool) (D R : Finset (ZMod m)) (x : ZMod M → ZMod N) : Prop :=
  (∀ b ∈ R, b ∉ D) ∧ ∀ b ∉ D,
    (∀ i ∈ slices M b, step d x i = 0) ∧ (b ∈ R ↔ ∃ i ∈ slices M b, x i ≠ 0)

theorem retained_persists {d : Bool} {D R : Finset (ZMod m)} {x : ZMod M → ZMod N}
    (h : Matches d D R x) {b : ZMod m} (hb : b ∈ R) (i : ZMod M) (hi : i ∈ slices M b) :
    x i ≠ 0 := by
  obtain ⟨hs,he⟩ := h.2 b (h.1 b hb)
  obtain ⟨j,hj,hne⟩ := he.mp hb
  rwa [block_constant hs i hi, ← block_constant hs j hj]

theorem quiet_zero {d : Bool} {D : Finset (ZMod m)} {x : ZMod M → ZMod N}
    (hM : m ≤ M) (h : Matches d D ∅ x) (hb : 0 ∉ D) : x 0 = 0 := by
  have hi : (0 : ZMod M) ∈ slices M (0 : ZMod m) := by
    rw [slices_owner hM]
    let T := Cubical.TimeBlocks.balanced M m hM
    have hz : T.start 0 = 0 := by simp [Cubical.TimeBlocks.start,T.zero]
    exact hz ▸ T.owner_start 0
  by_contra hn
  exact Finset.notMem_empty _ ((h.2 _ hb).2.mpr ⟨0,hi,hn⟩)

end
end PolymerGas.Activity
