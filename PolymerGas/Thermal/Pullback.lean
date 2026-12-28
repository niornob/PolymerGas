import PolymerGas.Thermal.InsideAlgebra

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {J K B : Type} [Fintype J] [Fintype K] [Fintype B]
    [DecidableEq J] [DecidableEq K] [DecidableEq B]
    (e : J ≃ K × B) (U : Matrix J J ℂ)

/-- Discard the ancillas by inserting their identity before propagating
the output observable backwards through the unitary. -/
def pull (T : Matrix K K ℂ) := Uᴴ * insideLift e T * U

variable (hU : Uᴴ * U = 1) (hV : U * Uᴴ = 1)

include hU in
theorem pull_one : pull e U 1 = 1 := by
  change Uᴴ * insideHom e 1 * U = 1
  rw [map_one,mul_one,hU]

include hV in
theorem pull_mul (T V : Matrix K K ℂ) : pull e U (T * V) = pull e U T * pull e U V := by
  change Uᴴ * insideHom e (T * V) * U =
    (Uᴴ * insideHom e T * U) * (Uᴴ * insideHom e V * U)
  rw [map_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (Uᴴ * insideHom e T) U Uᴴ,hV,mul_one]

include hU hV in
theorem pull_product {α : Type} (F : α → Matrix K K ℂ) (l : List α) :
    pull e U (l.map F).prod = (l.map fun i => pull e U (F i)).prod := by
  induction l with
  | nil => exact pull_one e U hU
  | cons i l ih => rw [List.map_cons,List.prod_cons,pull_mul e U hV,ih,List.map_cons,List.prod_cons]

end
end PolymerGas.Thermal
