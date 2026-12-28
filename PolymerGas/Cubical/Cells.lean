import PolymerGas.Geometry.Dual
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset

/-! A periodic cube has a base vertex and an ordered set of active axes.
Use the inherited order of Fin d. Cells outside degrees 0 through d are empty. -/

namespace PolymerGas.Cubical

abbrev Vertex (d L : ℕ) := Fin d → ZMod L
abbrev Cube (d L : ℕ) := Vertex d L × Finset (Fin d)
abbrev Cell (d L : ℕ) (p : ℤ) := { c : Cube d L // (c.2.card : ℤ) = p }

variable {d L : ℕ} {p : ℤ}

def face (c : Cube d L) (i : Fin d) (t : ZMod L) : Cube d L :=
  (c.1 + Pi.single i t, c.2.erase i)

theorem face_comm (c : Cube d L) (i j : Fin d) (t u : ZMod L) :
    face (face c i t) j u = face (face c j u) i t := by
  exact Prod.ext (add_right_comm _ _ _) Finset.erase_right_comm

theorem face_degree (c : Cell d L (p+1)) (i : Fin d) (hi : i ∈ c.val.2) (t : ZMod L) :
    ((face c.val i t).2.card : ℤ) = p := by
  have hc := c.property
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  simp only [face, Finset.card_erase_of_mem hi]
  omega

theorem degree_bounds (c : Cell d L p) : 0 ≤ p ∧ p ≤ d := by
  have hs := Finset.card_le_univ c.val.2
  rw [Fintype.card_fin] at hs
  have := c.property
  omega

theorem face_period_one (c : Cube d 1) (i : Fin d) : face c i 1 = face c i 0 := by
  rw [show (1 : ZMod 1) = 0 by decide]

/-- Separate the base point from the active directions. -/
def splitCell (d L n : ℕ) :
    Cell d L n ≃ Vertex d L × ↥(Finset.univ.powersetCard n : Finset (Finset (Fin d))) where
  toFun c := (c.val.1, ⟨c.val.2, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Int.ofNat_inj.mp c.property⟩⟩)
  invFun v := ⟨(v.1, v.2.val), by simp only [(Finset.mem_powersetCard.mp v.2.property).2]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_cell (d L n : ℕ) [NeZero L] :
    Fintype.card (Cell d L n) = L ^ d * d.choose n := by
  rw [Fintype.card_congr (splitCell d L n), Fintype.card_prod]
  simp [Vertex, ZMod.card]

end PolymerGas.Cubical
