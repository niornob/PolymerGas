import PolymerGas.Cubical.Axes
import PolymerGas.Cubical.Boundary
import Mathlib.Algebra.BigOperators.Fin

/-! Horizontal cells and prisms in the last coordinate. -/

namespace PolymerGas.Cubical

variable {d L : ℕ}

def prism (c : Cube d L) (n : ZMod L) (v : Bool) : Cube (d+1) L :=
  (Fin.snoc (α := fun _ => ZMod L) c.1 n, axes c.2 v)

def project (c : Cube (d+1) L) : Cube d L :=
  (fun i => c.1 i.castSucc, Finset.univ.filter (fun i => i.castSucc ∈ c.2))

theorem project_prism (c : Cube d L) (n : ZMod L) (v : Bool) :
    project (prism c n v) = c := by
  apply Prod.ext
  · funext i
    simp [project, prism]
  · ext i
    simp [project, prism]

theorem prism_project (c : Cube (d+1) L) :
    prism (project c) (c.1 (Fin.last d)) (decide (Fin.last d ∈ c.2)) = c := by
  apply Prod.ext
  · funext i
    cases i using Fin.lastCases <;> simp [project, prism]
  · ext i
    cases i using Fin.lastCases <;> simp [project, prism]

theorem prism_eq {a c : Cube d L} {m n : ZMod L} {u v : Bool} :
    prism a m u = prism c n v ↔ a = c ∧ m = n ∧ u = v := by
  constructor
  · intro h
    have ha := congrArg project h
    have hm := congrArg (fun b => b.1 (Fin.last d)) h
    have hu := congrArg (fun b => decide (Fin.last d ∈ b.2)) h
    simp only [project_prism] at ha
    simp [prism] at hm hu
    exact ⟨ha, hm, hu⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem face_old (c : Cube d L) (n : ZMod L) (v : Bool) (i : Fin d) (t : ZMod L) :
    face (prism c n v) i.castSucc t = prism (face c i t) n v := by
  apply Prod.ext
  · funext j
    cases j using Fin.lastCases with
    | last => simp [prism, face, (Fin.castSucc_lt_last i).ne.symm]
    | cast j => simp [prism, face, Pi.single_apply]
  · exact axes_erase _ _ _

theorem face_end (c : Cube d L) (n t : ZMod L) :
    face (prism c n true) (Fin.last d) t = prism c (n+t) false := by
  apply Prod.ext
  · funext j
    cases j using Fin.lastCases with
    | last => simp [prism, face]
    | cast j => simp [prism, face, (Fin.castSucc_lt_last j).ne]
  · exact axes_end _

variable {R : Type} [CommRing R]

theorem diff_horizontal (f : Cube (d+1) L → R) (c : Cube d L) (n : ZMod L) :
    diff f (prism c n false) = diff (fun a => f (prism a n false)) c := by
  unfold diff
  rw [Fin.sum_univ_castSucc]
  simp only [face_old, show (prism c n false).2 = axes c.2 false from rfl, coeff_old,
    coeff_last, Bool.false_eq_true, if_false, zero_mul, add_zero]

theorem diff_vertical (f : Cube (d+1) L → R) (c : Cube d L) (n : ZMod L) :
    diff f (prism c n true) = diff (fun a => f (prism a n true)) c +
      (-1 : R)^c.2.card * (f (prism c (n+1) false) - f (prism c n false)) := by
  unfold diff
  rw [Fin.sum_univ_castSucc]
  simp only [face_old, face_end, show (prism c n true).2 = axes c.2 true from rfl, coeff_old,
    coeff_last, if_true, add_zero]

end PolymerGas.Cubical
