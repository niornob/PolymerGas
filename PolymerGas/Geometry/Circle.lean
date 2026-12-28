import PolymerGas.Geometry.Dual
import PolymerGas.Geometry.Time

/-! The cellular time circle, with one vertex and one edge per time index. -/

namespace PolymerGas.TimeCircle

open Matrix

variable (R : Type) [CommRing R] (M : ℕ) [NeZero M]

abbrev Cell (p : ℤ) := { _i : ZMod M // p = 0 ∨ p = 1 }

def matrix (p : ℤ) : Matrix (Cell M p) (Cell M (p+1)) R :=
  Matrix.of fun n i => timeEndpointCoeff 0 i.val n.val

def circle : Cellular R where
  cell := Cell M
  bd := matrix R M
  square p := by
    ext i j
    have hi := i.property
    have hj := j.property
    omega

/-- Label a dual cell by its primal partner. Its boundary is the transpose
with the sign convention of Appendix B. -/
def dual : Dual (circle R M) where
  cell := Cell M
  θ _ := Equiv.refl _
  bd p := (matrix R M p)ᵀ
  incidence _ _ _ := rfl

theorem single_edge : (circle R 1).bd 0 = 0 := by
  ext n i
  exact timeEndpointCoeff_mod_one 0 i.val n.val

example : (circle (ZMod 4) 2).bd 0 ⟨0, Or.inl rfl⟩ ⟨0, Or.inr rfl⟩ = 3 := by decide
example : (circle (ZMod 3) 2).bd 0 ⟨1, Or.inl rfl⟩ ⟨0, Or.inr rfl⟩ = 1 := by decide
example : (circle (ZMod 2) 1).bd 0 = 0 := single_edge _

end PolymerGas.TimeCircle
