import PolymerGas.Geometry.Dual

namespace PolymerGas.Cubical

variable {L : ℕ} [NeZero L] {R : Type} [CommRing R]

/-- The oriented sum along the standard arc from zero to `x`. -/
def arc (g : ZMod L → R) (x : ZMod L) : R :=
  ∑ t ∈ Finset.range x.val, g (t : ZMod L)

theorem full_arc (g : ZMod L → R) :
    ∑ t ∈ Finset.range L, g (t : ZMod L) = ∑ t, g t := by
  refine Finset.sum_bij (fun t _ => (t : ZMod L)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb he
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

theorem arc_step (g : ZMod L → R) (x : ZMod L) :
    arc g (x+1) - arc g x = g x - (if x = -1 then ∑ t, g t else 0) := by
  have hc : ((x.val + 1 : ℕ) : ZMod L) = x+1 := by rw [Nat.cast_add_one, ZMod.natCast_zmod_val]
  by_cases h : x.val+1 < L
  · have hv : (x+1).val = x.val+1 := hc ▸ ZMod.val_natCast_of_lt h
    have hx : x ≠ -1 := by
      intro hx
      rw [hx, neg_add_cancel, ZMod.val_zero] at hv
      omega
    unfold arc
    rw [if_neg hx, hv, Finset.sum_range_succ, ZMod.natCast_zmod_val]
    ring
  · have hl := x.val_lt
    have he : x.val+1 = L := by omega
    rw [he, ZMod.natCast_self] at hc
    have hx : x = -1 := eq_neg_of_add_eq_zero_left hc.symm
    rw [if_pos hx, ← full_arc]
    unfold arc
    rw [← hc, ZMod.val_zero, ← congrArg Finset.range he, Finset.sum_range_succ,
      ZMod.natCast_zmod_val, Finset.range_zero, Finset.sum_empty]
    ring

/-- Discrete gradients telescope along the standard arc. -/
theorem arc_diff (f : ZMod L → R) (x : ZMod L) :
    arc (fun t => f (t+1) - f t) x = f x - f 0 := by
  simpa [arc] using (Finset.sum_range_sub (fun n => f (n : ZMod L)) x.val)

end PolymerGas.Cubical
