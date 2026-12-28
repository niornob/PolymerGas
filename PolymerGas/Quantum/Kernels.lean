import PolymerGas.Quantum.Exponential
import PolymerGas.Quantum.Weights

/-! Exact matrix elements of the two transfer factors in Appendix C. -/

namespace PolymerGas.Quantum
open Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (τ : ℂ)
  (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ)

/-- Horizontal factors in one time slice. -/
def horizontal (s : X.Col (p+1)) : ℂ :=
  (∏ c, Wpar τ (K c) (X.d (p+1) s c)) * ∏ b, Vpar τ (h b) (s b)

/-- Vertical factors for one time difference and one assignment on the slab. -/
def vertical (y : X.Col (p+1)) (n : X.Col p) : ℂ :=
  (∏ a, Vperp τ (J a) (n a)) *
    ∏ b, Wperp p τ (g b) (X.d p n b + (-1 : ZMod N) ^ (p+1) * y b)

theorem Hz_kernel :
    NormedSpace.exp ((-τ) • Hz X p K h) = diagonal (horizontal X p τ K h) := by
  apply Matrix.ext_of_mulVec_single
  intro s
  have he := exp_mulVec ((-τ) • Hz X p K h) (Pi.single s 1) (τ * score K h (X.d (p+1) s) s)
    (by rw [smul_mulVec, Hz_basis, smul_smul, neg_mul_neg])
  rw [he, score_exp, diagonal_mulVec_single, mul_one]
  funext t
  by_cases ht : t = s
  · subst t
    simp [horizontal]
  · simp [ht]

theorem Hx_kernel (s t : X.Col (p+1)) :
    NormedSpace.exp ((-τ) • Hx X p J g) s t =
      ∑ n, vertical X p τ J g (t - s) n := by
  have hv (j : X.Col (p+1)) :
      NormedSpace.exp ((-τ) • Hx X p J g) *ᵥ wave j =
        Complex.exp (τ * score J g (X.boundary p j) j) • wave j := by
    apply exp_mulVec
    rw [smul_mulVec, Hx_wave, smul_smul, neg_mul_neg]
  rw [wave_kernel _ _ hv, vertical_sum]
  rfl

/-- Order is Z then X in the matrix product. -/
def transfer : Op N (X.cell (p+1)) :=
  NormedSpace.exp ((-τ) • Hz X p K h) * NormedSpace.exp ((-τ) • Hx X p J g)

theorem transfer_apply (s t : X.Col (p+1)) :
    transfer X p τ J K g h s t =
      horizontal X p τ K h s * ∑ n, vertical X p τ J g (t - s) n := by
  rw [transfer, Hz_kernel, Matrix.diagonal_mul, Hx_kernel]

end
end PolymerGas.Quantum
