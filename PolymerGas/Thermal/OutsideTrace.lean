import PolymerGas.Thermal.SplitKet

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open scoped Kronecker
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq A] (e : I ≃ A × B)

/-- An operator on the complementary sites with identity on the pinned sites. -/
def outsideLift (T : Matrix B B ℂ) :=
  ((1 : Matrix A A ℂ) ⊗ₖ T).submatrix e e

omit [DecidableEq A] in
theorem trace_split (M : Matrix (A × B) (A × B) ℂ) :
    trace (M.submatrix e e) = trace M :=
  e.sum_comp fun i => M i i

theorem outside_trace (T : Matrix B B ℂ) :
    trace (outsideLift e T) = Fintype.card A * trace T := by
  rw [outsideLift,trace_split,trace_kronecker,trace_one]

theorem pin_trace [DecidableEq B] (v : A → ℂ) (hv : star v ⬝ᵥ v = 1) (T : Matrix B B ℂ) :
    trace (localPin e v * outsideLift e T) = trace T := by
  rw [localPin,outsideLift,submatrix_mul_equiv,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,trace_split,trace_kronecker,trace_vecMulVec,
    dotProduct_comm,hv,one_mul]

theorem pin_factor {N : ℕ} [NeZero N] {J : Type} [Fintype J] [DecidableEq J]
    (U : Finset J) (v : (U → ZMod N) → ℂ) (hv : star v ⬝ᵥ v = 1)
    (T : Quantum.Op N {i // i ∉ U}) :
    (N : ℂ)^U.card * trace (localPin (quditSplit N U) v * outsideLift (quditSplit N U) T) =
      trace (outsideLift (quditSplit N U) T) := by
  rw [pin_trace _ v hv,outside_trace]
  simp [ZMod.card]

end
end PolymerGas.Thermal
