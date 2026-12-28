import PolymerGas.Gas.Local

/-! Transform the plaquette weights and sum each field coordinate.
The two scales are powers of the positive square root of the modulus. -/

namespace PolymerGas.Duality
open Matrix ZMod AddChar Gas
noncomputable section

def scale (N : ℕ) (I : Type) [Fintype I] : ℂ :=
  (Real.sqrt N : ℂ) ^ Fintype.card I

variable {N : ℕ} [NeZero N] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

theorem root_ne (N : ℕ) [NeZero N] : (Real.sqrt N : ℂ) ≠ 0 := by
  have hn := NeZero.pos N
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem scale_ne (N : ℕ) [NeZero N] (I : Type) [Fintype I] : scale N I ≠ 0 :=
  pow_ne_zero _ (root_ne N)

omit [NeZero N] in
theorem scale_sq (N : ℕ) (I : Type) [Fintype I] :
    scale N I ^ 2 = (N : ℂ) ^ Fintype.card I := by
  have h : (Real.sqrt N : ℂ) ^ 2 = N := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  rw [scale, ← pow_mul, mul_comm, pow_mul, h]

def forward (W : C → ZMod N → ℂ) (i : C) := Fourier.transform N (W i)
def reflected (V : I → ZMod N → ℂ) (i : I) (x : ZMod N) := Fourier.transform N (V i) (-x)

theorem edge_sum (v : ZMod N → ℂ) (b : ZMod N) :
    (∑ x, v x * stdAddChar (b * x)) = (Real.sqrt N : ℂ) * Fourier.transform N v (-b) := by
  rw [Fourier.transform_apply, ← mul_assoc, mul_inv_cancel₀ (root_ne N), one_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_neg, neg_neg, mul_comm x b, mul_comm (v x)]

theorem edge_product (V : I → ZMod N → ℂ) (b : I → ZMod N) :
    (∑ x, (∏ i, V i (x i)) * stdAddChar (b ⬝ᵥ x)) =
      scale N I * ∏ i, reflected V i (b i) := by
  rw [← Quantum.character_product V b]
  simp_rw [edge_sum, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, scale, reflected]

theorem inverse_sum (w : ZMod N → ℂ) (a : ZMod N) :
    w a * (Real.sqrt N : ℂ) = ∑ k, Fourier.transform N w k * stdAddChar (a * k) := by
  have h := congrFun (Fourier.inverse_transform N w) a
  rw [Fourier.inverse_apply] at h
  rw [← h, mul_comm _ (Real.sqrt N : ℂ), ← mul_assoc, mul_inv_cancel₀ (root_ne N), one_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm k a, mul_comm]

theorem inverse_product (W : C → ZMod N → ℂ) (a : C → ZMod N) :
    (∏ c, W c (a c)) * scale N C =
      ∑ y, (∏ c, forward W c (y c)) * stdAddChar (a ⬝ᵥ y) := by
  rw [← Quantum.character_product (forward W) a]
  have hs : scale N C = ∏ _ : C, (Real.sqrt N : ℂ) := by simp [scale]
  rw [hs, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => inverse_sum (W c) (a c)

variable (D : (I → ZMod N) →ₗ[ZMod N] (C → ZMod N))
    (B : (C → ZMod N) →ₗ[ZMod N] (I → ZMod N))
    (W : C → ZMod N → ℂ) (V : I → ZMod N → ℂ)
    (q : C → ZMod N) (r : I → ZMod N)

theorem raw_cross (h : ∀ x y, D x ⬝ᵥ y = x ⬝ᵥ B y) :
    partition D W V q r * scale N C =
      partition B (reflected V) (forward W) r q * scale N I := by
  unfold partition
  rw [Finset.sum_mul, Finset.sum_mul]
  have expand (x : I → ZMod N) :
      stdAddChar (x ⬝ᵥ r) * (∏ c, W c ((D x + q) c)) * (∏ i, V i (x i)) * scale N C =
      ∑ y, stdAddChar (y ⬝ᵥ q) * (∏ c, forward W c (y c)) *
        ((∏ i, V i (x i)) * stdAddChar ((B y + r) ⬝ᵥ x)) := by
    rw [mul_right_comm _ _ (scale N C), mul_assoc _ _ (scale N C), inverse_product,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [add_dotProduct, h, dotProduct_comm q, dotProduct_comm (B y + r), dotProduct_add,
      map_add_eq_mul, map_add_eq_mul]
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, edge_product]
  ring

theorem raw (h : ∀ x y, D x ⬝ᵥ y = x ⬝ᵥ B y) :
    partition D W V q r / scale N I =
      partition B (reflected V) (forward W) r q / scale N C :=
  (div_eq_div_iff (scale_ne N I) (scale_ne N C)).mpr (raw_cross D B W V q r h)

end
end PolymerGas.Duality
