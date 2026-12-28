import PolymerGas.Quantum.Hamiltonian

/-! Resolution of a ket into Fourier columns, with one inverse N per cell. -/

namespace PolymerGas.Quantum
open Matrix ZMod AddChar
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem character_dot (x j : ι → ZMod N) :
    stdAddChar (x ⬝ᵥ j) = ∏ i, stdAddChar (x i * j i) := by
  classical
  unfold dotProduct
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, map_add_eq_mul, ih]

/-- Separate a sum of independent character polynomials into local sums. -/
theorem character_product (f : ι → ZMod N → ℂ) (x : ι → ZMod N) :
    (∏ i, ∑ k, f i k * stdAddChar (x i * k)) =
      ∑ j : ι → ZMod N, (∏ i, f i (j i)) * stdAddChar (x ⬝ᵥ j) := by
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib, character_dot]

theorem wave_delta (x : ι → ZMod N) :
    (∑ j : ι → ZMod N, (∏ _i : ι, (N : ℂ)⁻¹) * stdAddChar (x ⬝ᵥ j)) =
      if x = 0 then 1 else 0 := by
  rw [← character_product (fun _ _ => (N : ℂ)⁻¹) x]
  simp_rw [← Finset.mul_sum, Fourier.delta]
  split
  · next h => simp [h]
  · next h =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem wave_resolution (t : ι → ZMod N) :
    (Pi.single t 1 : (ι → ZMod N) → ℂ) =
      ∑ j : ι → ZMod N, ((∏ _i : ι, (N : ℂ)⁻¹) * stdAddChar (t ⬝ᵥ j)) • wave j := by
  funext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wave, mul_assoc,
    ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_dotProduct]
  simp only [wave_delta, sub_eq_zero, Pi.single_apply, eq_comm]

theorem wave_kernel (A : Op N ι) (f : (ι → ZMod N) → ℂ)
    (h : ∀ j, A *ᵥ wave j = f j • wave j) (s t : ι → ZMod N) :
    A s t = ∑ j : ι → ZMod N,
      f j * (∏ _i : ι, (N : ℂ)⁻¹) * stdAddChar ((t - s) ⬝ᵥ j) := by
  have he : A s t = (A *ᵥ Pi.single t 1) s := by rw [mulVec_single_one]; rfl
  rw [he, wave_resolution, mulVec_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mulVec_smul, h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, wave,
    sub_dotProduct, sub_eq_add_neg, map_add_eq_mul]
  ring

end
end PolymerGas.Quantum
