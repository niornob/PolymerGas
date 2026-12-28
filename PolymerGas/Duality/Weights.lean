import PolymerGas.Duality.Normalization

/-! The four Fourier identities in the dual weight table. -/

namespace PolymerGas.Duality
open Quantum ZMod
noncomputable section

variable {N : ℕ} [NeZero N] (p : ℕ) (τ : ℂ)

def signIndex (p N : ℕ) : ZMod N ≃ ZMod N :=
  let e := (-1 : ZMod N) ^ (p+1)
  have he : e * e = 1 := by
    unfold e
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  let h : Function.Involutive (fun n => e * n) := fun n => by
    change e * (e * n) = n
    rw [← mul_assoc, he, one_mul]
  h.toPerm

def signModes (p : ℕ) (g : ZMod N → ℂ) : ZMod N → ℂ :=
  fun i => g (signIndex p N i)

omit [NeZero N] in
theorem signModes_twice (g : ZMod N → ℂ) : signModes p (signModes p g) = g := by
  funext i
  exact congrArg g ((signIndex p N).symm_apply_apply i)

theorem signed_modes (g : ZMod N → ℂ) (j : ZMod N) :
    modes (signModes p g) j = modes g (signIndex p N j) := by
  symm
  apply Fintype.sum_equiv (signIndex p N)
  intro n
  have he : signModes p g (signIndex p N n) = g n := congrFun (signModes_twice p g) n
  rw [he]
  change g n * stdAddChar (n * ((-1 : ZMod N)^(p+1) * j)) =
    g n * stdAddChar ((-1 : ZMod N)^(p+1) * n * j)
  rw [mul_left_comm n, mul_assoc]

theorem transform_factor (c : ℂ) (f : ZMod N → ℂ) (x : ZMod N) :
    Fourier.transform N (fun i => c * f i) x = c * Fourier.transform N f x := by
  rw [Fourier.transform_apply, Fourier.transform_apply, mul_left_comm c, Finset.mul_sum _ _ c]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem Vperp_dual (J : ℂ) (x : ZMod N) :
    Fourier.transform N (Vperp τ J) (-x) =
      (Real.sqrt N : ℂ)⁻¹ * Wpar τ J x := by
  rw [← Vperp_transform, edge_sum, ← mul_assoc, inv_mul_cancel₀ (root_ne N), one_mul]

theorem Wpar_dual (K : ℂ) (x : ZMod N) :
    Fourier.transform N (Wpar τ K) x =
      (Real.sqrt N : ℂ) * Vperp τ K x := by
  have h : (Wpar τ K : ZMod N → ℂ) =
      fun y => (Real.sqrt N : ℂ) * Fourier.transform N (Vperp τ K) (-y) := by
    funext y
    rw [Vperp_dual, ← mul_assoc, mul_inv_cancel₀ (root_ne N), one_mul]
  rw [h, transform_factor, reflected_twice]

theorem Vpar_dual (g : ZMod N → ℂ) (x : ZMod N) :
    Fourier.transform N (Vpar τ g) (-x) =
      (Real.sqrt N : ℂ) * Wperp p τ (signModes p g) x := by
  have hs : (Real.sqrt N : ℂ) ^ 2 = N := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  have he : (Real.sqrt N : ℂ)⁻¹ = (Real.sqrt N : ℂ) / (N : ℂ) := by
    rw [← hs, sq, div_mul_eq_div_div, div_self (root_ne N), one_div]
  rw [Fourier.transform_apply, he, Wperp, Finset.mul_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (signIndex p N).symm
  intro j
  change _ = _ * (Complex.exp (τ * modes (signModes p g) ((signIndex p N).symm j)) *
    stdAddChar (signIndex p N ((signIndex p N).symm j) * x) / _)
  rw [signed_modes, Equiv.apply_symm_apply, mul_neg, neg_neg, Vpar]
  ring

theorem Wperp_dual (g : ZMod N → ℂ) (x : ZMod N) :
    Fourier.transform N (Wperp p τ g) x =
      (Real.sqrt N : ℂ)⁻¹ * Vpar τ (signModes p g) x := by
  have h : Wperp p τ g =
      fun y => (Real.sqrt N : ℂ)⁻¹ * Fourier.transform N (Vpar τ (signModes p g)) (-y) := by
    funext y
    rw [Vpar_dual p, signModes_twice, ← mul_assoc, inv_mul_cancel₀ (root_ne N), one_mul]
  rw [h, transform_factor, reflected_twice]

end
end PolymerGas.Duality
