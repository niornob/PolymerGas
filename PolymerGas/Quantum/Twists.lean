import PolymerGas.Quantum.Kernels

/-! Spectral projectors and the two Euclidean twist operators of §2. -/

namespace PolymerGas.Quantum
open Matrix ZMod AddChar
noncomputable section

variable {N : ℕ} [NeZero N] {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def spectral (U : Matrix I I ℂ) (j : ZMod N) : Matrix I I ℂ :=
  (N : ℂ)⁻¹ • ∑ m : ZMod N, stdAddChar (-(j*m)) • (U ^ m.val)

theorem spectral_eigen (U : Matrix I I ℂ) (v : I → ℂ) (x j : ZMod N)
    (hv : U *ᵥ v = stdAddChar x • v) :
    spectral U j *ᵥ v = (if x = j then (1 : ℂ) else 0) • v := by
  have hp (m : ZMod N) : stdAddChar (-(j*m)) * stdAddChar x ^ m.val =
      stdAddChar ((x-j) * m) := by
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_comm m,
      ← map_add_eq_mul, sub_mul, sub_eq_add_neg, add_comm]
  rw [spectral, smul_mulVec, sum_mulVec]
  simp_rw [smul_mulVec, pow_eigen U v _ hv, smul_smul, hp]
  rw [← Finset.sum_smul, smul_smul, Fourier.delta]
  simp only [sub_eq_zero]

omit [NeZero N] in
theorem Wpar_eq_lambda (τ J : ℂ) (x : ZMod N) :
    Wpar τ J x = 1 + (Complex.exp (τ * J) - 1) * delta x := by
  unfold Wpar delta
  split <;> simp

/-- Ratio of Boltzmann eigenvalues in the spectral projectors of U. -/
def twist (U : Matrix I I ℂ) (τ J : ℂ) (a : ZMod N) : Matrix I I ℂ :=
  ∑ j : ZMod N, (Wpar τ J (j+a) / Wpar τ J j) • spectral U j

theorem twist_eigen (U : Matrix I I ℂ) (v : I → ℂ) (τ J : ℂ) (x a : ZMod N)
    (hv : U *ᵥ v = stdAddChar x • v) :
    twist U τ J a *ᵥ v = (Wpar τ J (x+a) / Wpar τ J x) • v := by
  rw [twist, sum_mulVec, Finset.sum_eq_single x]
  · rw [smul_mulVec, spectral_eigen U v x x hv, if_pos rfl, one_smul]
  · intro j _ hj
    rw [smul_mulVec, spectral_eigen U v x j hv, if_neg (Ne.symm hj), zero_smul, smul_zero]
  · simp

def twists (U : A → Matrix I I ℂ) (τ : ℂ) (J : A → ℂ) (a : A → ZMod N) : Matrix I I ℂ :=
  (Finset.univ.toList.map fun i => twist (U i) τ (J i) (a i)).prod

theorem twists_eigen (U : A → Matrix I I ℂ) (v : I → ℂ) (τ : ℂ) (J : A → ℂ)
    (x a : A → ZMod N) (hv : ∀ i, U i *ᵥ v = stdAddChar (x i) • v) :
    twists U τ J a *ᵥ v = (∏ i, Wpar τ (J i) (x i + a i) / Wpar τ (J i) (x i)) • v := by
  have hl (l : List A) :
      (l.map fun i => twist (U i) τ (J i) (a i)).prod *ᵥ v =
        (l.map fun i => Wpar τ (J i) (x i + a i) / Wpar τ (J i) (x i)).prod • v := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mulVec_mulVec, ih, mulVec_smul, twist_eigen _ _ _ _ _ _ (hv i), smul_smul, mul_comm]
  simpa [twists] using hl Finset.univ.toList

/-- No denominator assumption is needed because every denominator is an exponential. -/
theorem twists_action (U : A → Matrix I I ℂ) (G : Matrix I I ℂ) (v : I → ℂ)
    (τ : ℂ) (J : A → ℂ) (x a : A → ZMod N) (z : ℂ)
    (hv : ∀ i, U i *ᵥ v = stdAddChar (x i) • v)
    (hg : G *ᵥ v = ((∏ i, Wpar τ (J i) (x i)) * z) • v) :
    (twists U τ J a * G) *ᵥ v = ((∏ i, Wpar τ (J i) (x i + a i)) * z) • v := by
  rw [← mulVec_mulVec, hg, mulVec_smul, twists_eigen _ _ _ _ _ _ hv,
    smul_smul, Finset.prod_div_distrib, mul_comm, ← mul_assoc]
  have hn : (∏ i, Wpar τ (J i) (x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)
  rw [div_mul_cancel₀ _ hn]

open scoped Classical
variable (X : Cellular (ZMod N)) (p : ℕ) (τ : ℂ)

def Ue (J : X.cell p → ℂ) (α : X.Col p) := twists (star X p) τ J α

def Um (K : X.cell (p+1+1) → ℂ) (b : X.Col (p+1+1)) := twists (plaquette X p) τ K b

variable (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ)

theorem Um_kernel (b : X.Col (p+1+1)) :
    Um X p τ K b * NormedSpace.exp ((-τ) • Hz X p K h) =
      diagonal (fun s => (∏ c, Wpar τ (K c) (X.d (p+1) s c + b c)) *
        ∏ a, Vpar τ (h a) (s a)) := by
  apply Matrix.ext_of_mulVec_single
  intro s
  have he := exp_mulVec ((-τ) • Hz X p K h) (Pi.single s 1) (τ * score K h (X.d (p+1) s) s)
    (by rw [smul_mulVec, Hz_basis, smul_smul, neg_mul_neg])
  rw [score_exp] at he
  rw [Um, twists_action _ _ _ _ _ _ b _ (fun c => plaquette_basis p c s) he,
    diagonal_mulVec_single, mul_one]
  funext t
  by_cases ht : t = s
  · subst t
    simp
  · simp [ht]

/-- Star eigenvalue labels in the Fourier basis include the parity sign. -/
def starLabel (j : X.Col (p+1)) : X.Col p :=
  (-1 : ZMod N) ^ (p+1) • X.boundary p j

def electricEigen (α : X.Col p) (j : X.Col (p+1)) : ℂ :=
  (∏ a, Wpar τ (J a) ((starLabel X p j + α) a)) * ∏ b, Vpar τ (g b) (j b)

theorem Ue_wave (α : X.Col p) (j : X.Col (p+1)) :
    (Ue X p τ J α * NormedSpace.exp ((-τ) • Hx X p J g)) *ᵥ wave j =
      electricEigen X p τ J g α j • wave j := by
  have he := exp_mulVec ((-τ) • Hx X p J g) (wave j) (τ * score J g (X.boundary p j) j)
    (by rw [smul_mulVec, Hx_wave, smul_smul, neg_mul_neg])
  rw [score_exp] at he
  refine twists_action (star X p) _ _ τ J (starLabel X p j) α
    (∏ b, Vpar τ (g b) (j b)) (fun a => star_wave X p a j) ?_
  simpa [starLabel, Wpar, delta, smul_eq_mul] using he

theorem Ue_kernel (α : X.Col p) (s t : X.Col (p+1)) :
    (Ue X p τ J α * NormedSpace.exp ((-τ) • Hx X p J g)) s t =
      ∑ n, stdAddChar (n ⬝ᵥ α) * vertical X p τ J g (t - s) n := by
  rw [wave_kernel _ _ (Ue_wave X p τ J g α)]
  simp_rw [electricEigen, star_factor, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [vertical, source_factor, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold starLabel
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, X.stokes,
    dotProduct_comm n (X.boundary p j), dotProduct_comm α n, map_add_eq_mul, map_add_eq_mul]
  ring

end
end PolymerGas.Quantum
