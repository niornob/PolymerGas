import PolymerGas.Quantum.Resolution

/-! Local weights and their finite Fourier representations. -/

namespace PolymerGas.Quantum
open Matrix ZMod AddChar
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

def Wpar (τ K : ℂ) (x : ZMod N) := Complex.exp (τ * K * delta x)
def Vpar (τ : ℂ) (h : ZMod N → ℂ) (x : ZMod N) := Complex.exp (τ * modes h x)
def Vperp (τ J : ℂ) (n : ZMod N) := delta n + (Complex.exp (τ * J) - 1) / N
def Wperp (p : ℕ) (τ : ℂ) (g : ZMod N → ℂ) (x : ZMod N) :=
  ∑ j : ZMod N, Complex.exp (τ * modes g j) * stdAddChar ((-1 : ZMod N) ^ (p+1) * j * x) / N

theorem Vperp_transform (τ J : ℂ) (x : ZMod N) :
    (∑ n : ZMod N, Vperp τ J n * stdAddChar (x * n)) = Wpar τ J x := by
  simp only [Vperp, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    div_eq_mul_inv, mul_assoc, Fourier.delta, Wpar, delta]
  split <;> simp

theorem star_factor (τ : ℂ) (J : ι → ℂ) (x : ι → ZMod N) :
    (∏ i, Wpar τ (J i) (x i)) =
      ∑ n : ι → ZMod N, (∏ i, Vperp τ (J i) (n i)) * stdAddChar (x ⬝ᵥ n) := by
  simp_rw [← Vperp_transform]
  exact character_product (fun i => Vperp τ (J i)) x

/-- The two parity factors cancel on the time difference. -/
theorem source_factor (p : ℕ) (τ : ℂ) (g : ι → ZMod N → ℂ) (d y : ι → ZMod N) :
    (∏ i, Wperp p τ (g i) (d i + (-1 : ZMod N) ^ (p+1) * y i)) =
      ∑ j : ι → ZMod N, (∏ i, Vpar τ (g i) (j i)) * (∏ _i : ι, (N : ℂ)⁻¹) *
        stdAddChar ((((-1 : ZMod N) ^ (p+1)) • d + y) ⬝ᵥ j) := by
  let e := (-1 : ZMod N) ^ (p+1)
  have he : e * e = 1 := by
    unfold e
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hs (j a b : ZMod N) : e * j * (a + e * b) = (e * a + b) * j := by
    calc
      _ = e * a * j + (e * e) * b * j := by ring
      _ = _ := by rw [he, one_mul, add_mul]
  have hp := character_product (fun i k => Vpar τ (g i) k * (N : ℂ)⁻¹) (e • d + y)
  simp only [Finset.prod_mul_distrib] at hp
  rw [← hp]
  apply Finset.prod_congr rfl
  intro i _
  unfold Wperp
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Vpar, div_eq_mul_inv]
  rw [hs]
  ring

variable {κ : Type} [Fintype κ]

omit [DecidableEq ι] in
theorem score_exp (τ : ℂ) (J : ι → ℂ) (g : κ → ZMod N → ℂ) (x : ι → ZMod N) (j : κ → ZMod N) :
    Complex.exp (τ * score J g x j) =
      (∏ i, Wpar τ (J i) (x i)) * ∏ k, Vpar τ (g k) (j k) := by
  simp only [score, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_sum,
    Wpar, Vpar, mul_assoc]

open scoped Classical

/-- Conversion from the spectral sum to a sum over vertical P-cells. -/
theorem vertical_sum (X : Cellular (ZMod N)) (p : ℕ) (τ : ℂ)
    (J : X.cell p → ℂ) (g : X.cell (p+1) → ZMod N → ℂ) (y : X.Col (p+1)) :
    (∑ j : X.Col (p+1), Complex.exp (τ * score J g (X.boundary p j) j) *
      (∏ _b : X.cell (p+1), (N : ℂ)⁻¹) * stdAddChar (y ⬝ᵥ j)) =
    ∑ n : X.Col p, (∏ a, Vperp τ (J a) (n a)) *
      ∏ b, Wperp p τ (g b) (X.d p n b + (-1 : ZMod N) ^ (p+1) * y b) := by
  have hs (j : X.Col (p+1)) :
      (∏ a, Wpar τ (J a) (X.boundary p j a)) =
        ∏ a, Wpar τ (J a) (((-1 : ZMod N) ^ (p+1) • X.boundary p j) a) := by
    simp [Wpar, delta, smul_eq_mul]
  simp_rw [score_exp, hs, star_factor, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [source_factor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, X.stokes, dotProduct_comm n,
    map_add_eq_mul]
  ring

end
end PolymerGas.Quantum
