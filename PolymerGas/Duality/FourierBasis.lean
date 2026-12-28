import PolymerGas.Duality.OperatorMap
import PolymerGas.Duality.PhaseScale

/-! The product Fourier matrix. The row permutation incorporates both
the cell pairing and the sign of the Fourier exponent. -/
namespace PolymerGas.Duality
open Matrix ZMod AddChar
noncomputable section

variable {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (E : (J → ZMod N) ≃ (I → ZMod N))

def fourierRows : Matrix (J → ZMod N) (I → ZMod N) ℂ :=
  Matrix.of fun r c => unitScale N I * stdAddChar (E r ⬝ᵥ c)

omit [DecidableEq J] in
theorem rows_right : fourierRows E * (fourierRows E)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := Quantum.wave_delta (E i - E j)
  simp only [sub_eq_zero, E.injective.eq_iff] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.conjTranspose_apply, fourierRows, of_apply, of_apply, StarMul.star_mul,
    unitScale_star, phase_star, sub_dotProduct, sub_eq_add_neg, map_add_eq_mul,
    ← unitScale_sq]
  ring

theorem rows_left : (fourierRows E)ᴴ * fourierRows E = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := Quantum.wave_delta (j - i)
  simp only [sub_eq_zero] at h
  have he : (if j = i then (1:ℂ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
  rw [he] at h
  refine Eq.trans ?_ h
  apply Fintype.sum_equiv E
  intro r
  rw [Matrix.conjTranspose_apply, fourierRows, of_apply, of_apply, StarMul.star_mul,
    unitScale_star, phase_star, sub_dotProduct, sub_eq_add_neg, map_add_eq_mul,
    dotProduct_comm j, dotProduct_comm i, ← unitScale_sq]
  ring

def fourierBasis : BasisMap (I → ZMod N) (J → ZMod N) :=
  ⟨fourierRows E, rows_left E, rows_right E⟩

end
end PolymerGas.Duality
