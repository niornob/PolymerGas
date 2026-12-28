import PolymerGas.Point.Reduction
import PolymerGas.Point.Offset

/-! The coordinate of a shared token differs from each incident base by at most one, even for the dual cells. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ}

def siteCube : TorusSite D L → Cube D L
  | .inl a => a.val
  | .inr (.inl b) => b.val
  | .inr (.inr c) => c.val

def tokenCube : Token D L → Cube D L
  | .inl i => siteCube i
  | .inr w => w

def coord (c : Cube D 0) (j : Fin D) : ℤ := c.1 j

theorem face_coord {a b : Cube D 0} (h : IsFace a b) (j : Fin D) :
    coord b j ≤ coord a j ∧ coord a j ≤ coord b j + 1 := by
  rcases h.2 j with e | ⟨_,_,e⟩
  · change coord a j = coord b j at e
    omega
  · change coord a j = coord b j + 1 at e
    omega

theorem partner_coord {a b : Cube D 0} (h : IsFace a (partner b)) (j : Fin D) :
    coord b j - 1 ≤ coord a j ∧ coord a j ≤ coord b j := by
  by_cases hj : j ∈ b.2
  · have h' := (h.2 j).resolve_right (fun k => Finset.mem_compl.mp k.1 hj)
    have he : coord a j = coord b j := h'.trans (if_pos hj)
    omega
  · have he : coord (partner b) j = coord b j - 1 := if_neg hj
    have := face_coord h j
    omega

theorem token_coord {t : Token D 0} {i : TorusSite D 0} (h : covers t i) (j : Fin D) :
    coord (siteCube i) j - 1 ≤ coord (tokenCube t) j ∧
    coord (tokenCube t) j ≤ coord (siteCube i) j + 1 := by
  rcases t with (a | b | c) | w <;> rcases i with x | y | z <;>
    simp only [covers] at h <;> simp only [tokenCube,siteCube]
  · subst x; omega
  · have := face_coord h j; omega
  · have := face_coord h j; omega
  · subst y; omega
  · have := face_coord h j; omega
  · subst z; omega
  · have := partner_coord h j; omega

theorem neighbor_coord {i k : TorusSite D 0} (h : (spatialGraph D 0).meet i k) (j : Fin D) :
    coord (siteCube i) j - 2 ≤ coord (siteCube k) j ∧
    coord (siteCube k) j ≤ coord (siteCube i) j + 2 := by
  obtain ⟨t,hi,hk⟩ := h
  have := token_coord hi j
  have := token_coord hk j
  omega

end
end PolymerGas.Point
