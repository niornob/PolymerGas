import PolymerGas.Quantum.Resolution

namespace PolymerGas.Duality
open Matrix ZMod AddChar
noncomputable section

def unitScale (N : ℕ) (ι : Type) [Fintype ι] : ℂ :=
  ∏ _i : ι, (Real.sqrt N : ℂ)⁻¹

theorem unitScale_sq (N : ℕ) (ι : Type) [Fintype ι] :
    unitScale N ι * unitScale N ι = ∏ _i : ι, (N : ℂ)⁻¹ := by
  classical
  change (∏ _i : ι, (Real.sqrt N : ℂ)⁻¹) *
      (∏ _i : ι, (Real.sqrt N : ℂ)⁻¹) = ∏ _i : ι, (N : ℂ)⁻¹
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hroot : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  rw [← mul_inv, ← pow_two, hroot]

theorem unitScale_star (N : ℕ) (ι : Type) [Fintype ι] :
    star (unitScale N ι) = unitScale N ι := by
  simp [unitScale]

theorem phase_star {N : ℕ} [NeZero N] (x : ZMod N) :
    star (stdAddChar x) = stdAddChar (-x) := by
  simpa only [Complex.star_def] using (map_neg_eq_conj (stdAddChar (N := N)) x).symm

end
end PolymerGas.Duality
