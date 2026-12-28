import PolymerGas.Activity.ZeroFactors
import PolymerGas.Activity.ZeroLog
import PolymerGas.Trace.Neutral

/-! Evaluate the local factors at zero, before counting the flat cochains. -/

namespace PolymerGas.Activity
open Gas Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M]
    (J : X.cell p → ℝ) (K : X.cell (p+1+1) → ℝ)
    (g f : X.cell (p+1) → ZMod N → ℂ)

theorem zero_product (t : ℝ) :
    prefactor (Trace.W X p M t (fun a => K a) g) (Trace.V X p M t (fun a => J a) f) =
    ((∏ c, Complex.exp ((t:ℂ) * K c)) * ∏ b, zeroMode t (g b)) ^ M *
      ((∏ b, zeroMode t (f b)) * ∏ a, Complex.exp ((t:ℂ) * J a) / N) ^ M := by
  rw [prefactor,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Fintype.prod_prod_type, Trace.W, Trace.V, Sum.elim_inl, Sum.elim_inr,
    slice_zero_factor, source_zero_factor, slab_zero_factor, zeroMode,
    Finset.prod_const, Finset.card_univ, ZMod.card, mul_pow]

theorem time_product {I : Type} [Fintype I] (β : ℝ) (u : I → ℝ) :
    (∏ i, Complex.exp ((↑(β/M : ℝ) : ℂ) * u i)) ^ M =
      Complex.exp ((β:ℂ) * (∑ i, u i : ℝ)) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [← Complex.exp_sum, ← Complex.exp_nat_mul, ← Finset.mul_sum]
  push_cast
  congr 1
  field_simp

theorem prefactor_power (β : ℝ) :
    prefactor (Trace.W X p M (↑(β/M : ℝ)) (fun a => K a) g)
      (Trace.V X p M (↑(β/M : ℝ)) (fun a => J a) f) *
      (N : ℂ) ^ (M * Fintype.card (X.cell p)) =
    Complex.exp ((β:ℂ) * ((∑ a, J a : ℝ) + (∑ c, K c : ℝ))) *
      ∏ b, (zeroMode (β/M) (g b) * zeroMode (β/M) (f b)) ^ M := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [zero_product, mul_pow, mul_pow, time_product, Finset.prod_div_distrib,
    div_pow, time_product, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow, Finset.prod_mul_distrib, mul_pow, mul_add, Complex.exp_add]
  rw [Nat.mul_comm M, pow_mul]
  field_simp

end
end PolymerGas.Activity
