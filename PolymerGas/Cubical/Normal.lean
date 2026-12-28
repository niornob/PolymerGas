import PolymerGas.Cubical.Seam
import PolymerGas.Cubical.Primitive

/-! Each closed cochain is a coboundary plus one coefficient per
direction set, supported where the corresponding coordinates wrap. -/

namespace PolymerGas.Cubical
open scoped Classical
noncomputable section

variable {d L : ℕ} {R : Type} [CommRing R]

def normal (k : Finset (Fin d) → R) (c : Cube d L) : R :=
  if onSeam c then k c.2 else 0

theorem normal_horizontal (h v : Finset (Fin d) → R) (c : Cube d L) (n : ZMod L) :
    normal (combine h v) (prism c n false) = normal h c := by
  unfold normal
  simp only [onSeam_prism, show (prism c n false).2 = axes c.2 false from rfl, combine_axes]
  simp

theorem normal_vertical (h v : Finset (Fin d) → R) (c : Cube d L) (n : ZMod L) :
    normal (combine h v) (prism c n true) = if n = -1 then normal v c else 0 := by
  unfold normal
  simp only [onSeam_prism, show (prism c n true).2 = axes c.2 true from rfl, combine_axes]
  by_cases hn : n = -1 <;> simp [hn]

variable [NeZero L]

def correction (f : Cube (d+1) L → R) (a b : Cube d L → R) : Cube (d+1) L → R :=
  assemble (fun n c => a c + primitive f n c) (fun n => if n = -1 then b else 0)

theorem correction_horizontal (f : Cube (d+1) L → R) (hf : ∀ c, diff f c = 0)
    (a b : Cube d L → R) (c : Cube d L) (n : ZMod L) :
    diff (correction f a b) (prism c n false) =
      diff a c + (slice f n c - slice f 0 c) := by
  rw [diff_horizontal]
  simp only [correction, assemble_prism, Bool.false_eq_true, if_false]
  rw [diff_add, primitive_diff f hf]

theorem correction_vertical (f : Cube (d+1) L → R) (a b : Cube d L → R)
    (c : Cube d L) (n : ZMod L) :
    diff (correction f a b) (prism c n true) =
      (if n = -1 then diff b c else 0) +
      (slab f n c - if n = -1 then slabSum f c else 0) := by
  rw [diff_vertical]
  simp only [correction, assemble_prism, Bool.false_eq_true, if_false, if_true,
    add_sub_add_left_eq_sub, primitive_step]
  by_cases h : n = -1
  · simp [h]
  · simp [h, diff]

theorem normal_form (f : Cube d L → R) (hf : ∀ c, diff f c = 0) :
    ∃ (g : Cube d L → R) (k : Finset (Fin d) → R), ∀ c, f c = diff g c + normal k c := by
  induction d with
  | zero =>
    refine ⟨0, fun S => f (0, S), ?_⟩
    rintro ⟨x, S⟩
    have he : x = 0 := by funext i; exact Fin.elim0 i
    simp [diff, normal, he, onSeam]
  | succ d ih =>
    obtain ⟨a, h, ha⟩ := ih (slice f 0) (slice_closed f hf 0)
    obtain ⟨b, v, hb⟩ := ih (slabSum f) (slab_closed f hf)
    refine ⟨correction f a b, combine h v, ?_⟩
    intro z
    obtain ⟨c, n, u, rfl⟩ := prism_cases z
    cases u
    · rw [correction_horizontal f hf, normal_horizontal, ha c]
      change slice f n c = _
      ring
    · rw [correction_vertical, normal_vertical, hb c]
      change slab f n c = _
      split <;> ring

end
end PolymerGas.Cubical
