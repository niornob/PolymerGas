import PolymerGas.Cubical.Slicing

/-! A coordinate seam fixes the active coordinates at the wrapping edge. -/

namespace PolymerGas.Cubical

variable {d L : ℕ} {R : Type}

def onSeam (c : Cube d L) : Prop := ∀ i ∈ c.2, c.1 i = -1

theorem onSeam_prism (c : Cube d L) (n : ZMod L) (v : Bool) :
    onSeam (prism c n v) ↔ onSeam c ∧ (v = true → n = -1) := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [prism] using h i.castSucc (by simp [prism, hi])
    · intro hv
      simpa [prism] using h (Fin.last d) (by simp [prism, hv])
  · rintro ⟨hc, hn⟩ i hi
    cases i using Fin.lastCases with
    | last => simp [prism] at hi ⊢; exact hn hi
    | cast j => simp [prism] at hi ⊢; exact hc j hi

def dropAxes (S : Finset (Fin (d+1))) : Finset (Fin d) :=
  Finset.univ.filter (fun i => i.castSucc ∈ S)

theorem drop_axes (S : Finset (Fin d)) (v : Bool) : dropAxes (axes S v) = S := by
  ext i
  simp [dropAxes]

def combine (h v : Finset (Fin d) → R) (S : Finset (Fin (d+1))) : R :=
  if Fin.last d ∈ S then v (dropAxes S) else h (dropAxes S)

theorem combine_axes (h v : Finset (Fin d) → R) (S : Finset (Fin d)) (b : Bool) :
    combine h v (axes S b) = if b then v S else h S := by
  simp [combine, drop_axes]

def assemble (h v : ZMod L → Cube d L → R) (c : Cube (d+1) L) : R :=
  (if Fin.last d ∈ c.2 then v else h) (c.1 (Fin.last d)) (project c)

theorem assemble_prism (h v : ZMod L → Cube d L → R) (c : Cube d L) (n : ZMod L) (b : Bool) :
    assemble h v (prism c n b) = if b then v n c else h n c := by
  unfold assemble
  rw [project_prism]
  cases b <;> simp [prism]

theorem prism_cases (c : Cube (d+1) L) :
    ∃ (a : Cube d L) (n : ZMod L) (v : Bool), c = prism a n v :=
  ⟨_, _, _, (prism_project c).symm⟩

end PolymerGas.Cubical
