import PolymerGas.Cubical.Offset

/-! A translated segment includes its terminal vertex. Its edge bases
stop one step earlier. Integrals use the cut immediately before the origin. -/

namespace PolymerGas.Cubical

structure Segment (L : ℕ) where
  start : ZMod L
  width : ℕ
  short : width < L

variable {L : ℕ} [NeZero L]

namespace Segment

def vertex (I : Segment L) (n : ZMod L) : Prop := (n - I.start).val ≤ I.width
def edge (I : Segment L) (n : ZMod L) : Prop := (n - I.start).val < I.width

omit [NeZero L] in
theorem first (I : Segment L) : I.vertex I.start := by simp [vertex]

theorem endpoints (I : Segment L) {n : ZMod L} (h : I.edge n) :
    I.vertex n ∧ I.vertex (n+1) := by
  unfold edge at h
  unfold vertex
  rw [offset_succ _ _ (by have := I.short; omega)]
  exact ⟨h.le, h⟩

omit [NeZero L] in
theorem before (I : Segment L) {n : ZMod L} (hn : I.vertex n) {t : ℕ}
    (ht : t < (n-I.start).val) : I.edge (I.start + t) := by
  unfold vertex at hn
  unfold edge
  rw [offset_cast _ _ (by have := I.short; omega)]
  omega

end Segment

variable {R : Type} [CommRing R]

def pathSum (a : ZMod L) (g : ZMod L → R) (n : ZMod L) :=
  arc (fun i => g (a+i)) (n-a)

theorem path_gradient (a : ZMod L) (f : ZMod L → R) (n : ZMod L) :
    pathSum a (fun i => f (i+1) - f i) n = f n - f a := by
  have he := arc_diff (fun i => f (a+i)) (n-a)
  rw [show a+(n-a) = n by abel, add_zero] at he
  simpa only [pathSum, add_assoc] using he

theorem path_step (a : ZMod L) (g : ZMod L → R) (n : ZMod L) :
    pathSum a g (n+1) - pathSum a g n =
      g n - if n-a = -1 then ∑ i, g i else 0 := by
  have hs : ∑ i, g (a+i) = ∑ i, g i :=
    Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  unfold pathSum
  rw [show n+1-a = n-a+1 by abel, arc_step, hs, show a + (n-a) = n by abel]

theorem path_edge (I : Segment L) (g : ZMod L → R) {n : ZMod L} (hn : I.edge n) :
    pathSum I.start g (n+1) - pathSum I.start g n = g n := by
  have h : n-I.start ≠ -1 := by
    intro he
    have hu := offset_succ I.start n (lt_of_le_of_lt (Nat.succ_le_of_lt hn) I.short)
    rw [show n+1-I.start = (n-I.start)+1 by abel, he, neg_add_cancel, ZMod.val_zero] at hu
    omega
  rw [path_step, if_neg h, sub_zero]

end PolymerGas.Cubical
