import PolymerGas.Gauge.Static
import PolymerGas.Duality.Grading

/-! The spatial gauge law as a real probability measure. -/
namespace PolymerGas.Gauge
open Matrix Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℝ) (K : X.cell (p+1+1) → ℝ) (β : ℝ)

def H := energy X p (fun a => J a) (fun c => K c)

def weight (b : X.Col (p+1+1)) : ℝ :=
  Real.exp (β * ∑ c, K c * if b c = 0 then 1 else 0)

def Z : ℝ := ∑ φ, weight X p K β (X.d (p+1) φ)

def law (φ : X.Col (p+1)) : ℝ :=
  weight X p K β (X.d (p+1) φ) / Z X p K β

theorem Z_pos : 0 < Z X p K β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem law_pos (φ : X.Col (p+1)) : 0 < law X p K β φ :=
  div_pos (Real.exp_pos _) (Z_pos X p K β)

theorem law_total : ∑ φ, law X p K β φ = 1 := by
  unfold law
  rw [← Finset.sum_div]
  exact div_self (Z_pos X p K β).ne'

omit [NeZero N] in
theorem weight_cast (φ : X.Col (p+1)) :
    (weight X p K β (X.d (p+1) φ) : ℂ) =
      boltzmann X p (fun c => K c) β φ := by
  simp [weight, boltzmann, delta, Complex.ofReal_exp, apply_ite Complex.ofReal]

/-- A formal dual suffices to check Hermiticity, on any spatial complex. -/
def transposeDual : Dual X where
  cell := X.cell
  θ _ := Equiv.refl _
  bd i := (X.bd i)ᵀ
  incidence _ _ _ := rfl

theorem H_adjoint : (H X p J K)ᴴ = H X p J K := by
  unfold H energy
  apply (ofDual (transposeDual X) p 0).hermitian_energy <;> intros <;> simp

theorem electric_ne : electricFactor X p (fun a => J a) β ≠ 0 := by
  have he := gibbs_ne (H X p J 0) (H_adjoint X p J 0) β
  rw [H, trace_factor] at he
  exact right_ne_zero_of_mul he

theorem spatial_measure (φ : X.Col (p+1)) :
    NormedSpace.exp ((-(β : ℂ)) • H X p J K) φ φ /
      trace (NormedSpace.exp ((-(β : ℂ)) • H X p J K)) =
        (law X p K β φ : ℂ) := by
  rw [H, diagonal_entry, trace_factor, mul_div_mul_right _ _ (electric_ne X p J β)]
  simp only [law, Z, Complex.ofReal_div, Complex.ofReal_sum, weight_cast]

theorem magnetic_law (b : X.Col (p+1+1)) :
    reading β (H X p J K) (magneticOutcome X p b) =
      ((∑ φ, if X.d (p+1) φ = b then law X p K β φ else 0 : ℝ) : ℂ) := by
  rw [reading, magnetic_diagonal, Matrix.trace, Finset.sum_div, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [diag_apply, diagonal_mul]
  split
  · rw [one_mul, spatial_measure X p J K β]
  · simp

end
end PolymerGas.Gauge
