import PolymerGas.Pressure.Sources

namespace PolymerGas.Pressure

open Quantum

noncomputable section

def negMode (N : ℕ) : Mode N ≃ Mode N where
  toFun j := ⟨-j.val, by
    intro h
    apply j.property
    simpa using h⟩
  invFun j := ⟨-j.val, by
    intro h
    apply j.property
    simpa using h⟩
  left_inv j := by
    apply Subtype.ext
    simp
  right_inv j := by
    apply Subtype.ext
    simp

theorem negMode_twice {N : ℕ} (j : Mode N) : negMode N (negMode N j) = j := by
  apply Subtype.ext
  simp [negMode]

end
end PolymerGas.Pressure
