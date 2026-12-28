import PolymerGas.Cubical.Segment
import PolymerGas.Cubical.Closure
import PolymerGas.Cubical.Seam

/-! A box is a product of embedded intervals. A cell belongs only when
each active edge lies in its interval, including both endpoints. -/

namespace PolymerGas.Cubical

abbrev Box (d L : ℕ) := Fin d → Segment L

variable {d L : ℕ} [NeZero L]

def Inside (B : Box d L) (c : Cube d L) : Prop :=
  ∀ i, if i ∈ c.2 then (B i).edge (c.1 i) else (B i).vertex (c.1 i)

def InBox (B : Box d L) (p : ℤ) (c : Cell d L p) : Prop := Inside B c.val

theorem Inside.faces {B : Box d L} {a c : Cube d L} (hc : Inside B c)
    (h : IsFace a c) : Inside B a := by
  intro i
  have he := hc i
  rcases h.2 i with ha | ⟨hi, hn, ha⟩
  · rw [ha]
    by_cases hi : i ∈ a.2
    · rw [if_pos hi]
      rwa [if_pos (h.1 hi)] at he
    rw [if_neg hi]
    split at he
    · exact ((B i).endpoints he).1
    · exact he
  · rw [if_neg hn, ha]
    rw [if_pos hi] at he
    exact ((B i).endpoints he).2

def baseBox (B : Box (d+1) L) : Box d L := fun i => B i.castSucc
def endAxis (B : Box (d+1) L) : Segment L := B (Fin.last d)

omit [NeZero L] in
theorem inside_prism (B : Box (d+1) L) (c : Cube d L) (n : ZMod L) (v : Bool) :
    Inside B (prism c n v) ↔ Inside (baseBox B) c ∧
      (if v then (endAxis B).edge n else (endAxis B).vertex n) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [prism, baseBox] using h i.castSucc,
      by simpa [prism, endAxis] using h (Fin.last d)⟩
  · rintro ⟨hc, hn⟩ i
    cases i using Fin.lastCases with
    | last => simpa [prism, endAxis] using hn
    | cast j => simpa [prism, baseBox] using hc j

end PolymerGas.Cubical
