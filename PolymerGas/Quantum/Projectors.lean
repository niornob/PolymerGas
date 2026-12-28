import PolymerGas.Quantum.Code
import PolymerGas.Fourier
import Mathlib.GroupTheory.OrderOfElement

/-! Cyclic stabilizer averages and their action in the two bases. -/

namespace PolymerGas.Quantum
open Matrix ZMod AddChar
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Average the first N powers, including the identity. -/
def average (N : ℕ) [NeZero N] (U : Matrix I I ℂ) : Matrix I I ℂ :=
  (N : ℂ)⁻¹ • ∑ m : ZMod N, U ^ m.val

variable {N : ℕ} [NeZero N] (U : Matrix I I ℂ)

theorem mul_average (h : U ^ N = 1) : U * average N U = average N U := by
  rw [average, mul_smul_comm, Finset.mul_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
  intro i
  rw [← pow_succ']
  apply pow_eq_pow_of_modEq _ h
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

theorem pow_eigen (v : I → ℂ) (z : ℂ) (hv : U *ᵥ v = z • v) (m : ℕ) :
    (U ^ m) *ᵥ v = (z ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]

theorem average_eigen (v : I → ℂ) (x : ZMod N) (hv : U *ᵥ v = stdAddChar x • v) :
    average N U *ᵥ v = (if x = 0 then (1 : ℂ) else 0) • v := by
  have hp (m : ZMod N) : stdAddChar x ^ m.val = stdAddChar (x * m) := by
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_comm]
  rw [average, smul_mulVec, sum_mulVec]
  simp_rw [pow_eigen U v _ hv, hp]
  rw [← Finset.sum_smul, smul_smul, Fourier.delta]

theorem average_fixed_iff (h : U ^ N = 1) (v : I → ℂ) :
    average N U *ᵥ v = v ↔ U *ᵥ v = v := by
  constructor
  · intro hv
    calc U *ᵥ v = U *ᵥ (average N U *ᵥ v) := by rw [hv]
         _ = v := by rw [mulVec_mulVec, mul_average U h, hv]
  · intro hv
    simpa using average_eigen U v (0 : ZMod N) (by simpa using hv)

theorem average_idempotent (h : U ^ N = 1) :
    average N U * average N U = average N U := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec, average_fixed_iff U h, mulVec_mulVec, mul_average U h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shift_pow (a : ι → ZMod N) (m : ℕ) : shift a ^ m = shift (m • a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, succ_nsmul, shift_add]

theorem clock_pow (b : ι → ZMod N) (m : ℕ) : clock b ^ m = clock (m • b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, succ_nsmul, clock_add]

theorem shift_period (a : ι → ZMod N) : shift a ^ N = 1 := by
  rw [shift_pow, show N • a = 0 by ext i; simp [nsmul_eq_mul], shift_zero]

theorem clock_period (b : ι → ZMod N) : clock b ^ N = 1 := by
  rw [clock_pow, show N • b = 0 by ext i; simp [nsmul_eq_mul], clock_zero]

/-- Unnormalized Fourier column with a negative phase. -/
def wave (j s : ι → ZMod N) : ℂ := stdAddChar (-(s ⬝ᵥ j))

theorem shift_wave (a j : ι → ZMod N) :
    shift a *ᵥ wave j = stdAddChar (a ⬝ᵥ j) • wave j := by
  funext s
  change (∑ t, shift a s t * wave j t) = _
  rw [Finset.sum_eq_single (s - a)]
  · simp only [shift, of_apply, sub_add_cancel, if_true, one_mul, Pi.smul_apply,
      smul_eq_mul, wave, sub_dotProduct, neg_sub, ← map_add_eq_mul]
    rw [sub_eq_add_neg]
  · intro t _ ht
    have h : s ≠ t + a := fun e => ht (eq_sub_of_add_eq e.symm)
    simp [shift, h]
  · simp

open scoped Classical

variable (X : Cellular (ZMod N)) (p : ℕ)

theorem star_wave (a : X.cell p) (j : X.Col (p+1)) :
    star X p a *ᵥ wave j =
      stdAddChar ((-1 : ZMod N) ^ (p+1) * X.boundary p j a) • wave j := by
  rw [star, shift_wave, smul_dotProduct, X.stokes, single_one_dotProduct, smul_eq_mul]

theorem star_projection (a : X.cell p) (j : X.Col (p+1)) :
    average N (star X p a) *ᵥ wave j =
      (if X.boundary p j a = 0 then (1 : ℂ) else 0) • wave j := by
  rw [average_eigen _ _ _ (star_wave X p a j)]
  have he (z : ZMod N) : (-1 : ZMod N) ^ (p+1) * z = 0 ↔ z = 0 := by
    exact (isUnit_one.neg.pow _).mul_right_eq_zero
  simp only [he]

theorem plaquette_projection (c : X.cell (p+1+1)) (s : X.Col (p+1)) :
    average N (plaquette X p c) *ᵥ Pi.single s 1 =
      (if X.d (p+1) s c = 0 then (1 : ℂ) else 0) • (Pi.single s 1 : State X p) :=
  average_eigen _ _ _ (plaquette_basis p c s)

theorem code_iff_projectors (v : State X p) :
    v ∈ code X p ↔ (∀ a, average N (star X p a) *ᵥ v = v) ∧
      (∀ c, average N (plaquette X p c) *ᵥ v = v) := by
  have hs (a : X.cell p) : star X p a ^ N = 1 := shift_period _
  have hc (c : X.cell (p+1+1)) : plaquette X p c ^ N = 1 := clock_period _
  simp only [average_fixed_iff _ (hs _), average_fixed_iff _ (hc _)]
  rfl

end
end PolymerGas.Quantum
