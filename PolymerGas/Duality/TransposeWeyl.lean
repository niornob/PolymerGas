import PolymerGas.Quantum.Weyl

namespace PolymerGas.Duality
open Matrix

noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

omit [NeZero N] in
theorem shift_transpose (a : ι → ZMod N) : (Quantum.shift a)ᵀ = Quantum.shift (-a) := by
  ext i j
  change (if j = i + a then (1 : ℂ) else 0) = if i = j + -a then 1 else 0
  have heq : (j = i + a) ↔ (i = j + -a) := by
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  simp only [heq]

theorem clock_transpose (a : ι → ZMod N) : (Quantum.clock a)ᵀ = Quantum.clock a := by
  ext i j
  simp only [Matrix.transpose_apply, Quantum.clock, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

end
end PolymerGas.Duality
