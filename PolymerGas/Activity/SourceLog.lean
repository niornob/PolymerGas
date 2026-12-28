import PolymerGas.Activity.ZeroLog

/-! The logarithmic cost of the source arrays is independent of the number of slices. -/

namespace PolymerGas.Activity
open Gas Quantum
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] {I : Type} [Fintype I] {β s : ℝ}
    (g : I → ZMod N → ℂ)

def fieldLog (M : ℕ) (β : ℝ) (g : I → ZMod N → ℂ) :=
  ∑ i, (M : ℂ) * Complex.log (zeroMode (β/M) (g i))

omit [NeZero M] in
theorem field_exp (hb : 0 ≤ β) (hg : ∀ i, ∑ j, ‖g i j‖ ≤ s)
    (hq : Real.exp ((β/M)*s) - 1 ≤ 1/2) :
    Complex.exp (fieldLog M β g) = ∏ i, zeroMode (β/M) (g i) ^ M := by
  rw [fieldLog,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_nat_mul, (mode_log (g i) (by positivity) (hg i) hq).2.2.2]

theorem field_cost (hb : 0 ≤ β) (hg : ∀ i, ∑ j, ‖g i j‖ ≤ s)
    (hq : Real.exp ((β/M)*s) - 1 ≤ 1/2) :
    ‖fieldLog M β g‖ ≤ (Fintype.card I : ℝ) * (3 * β * s) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, 3 * β * s := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (mode_log (g i) (by positivity)
        (hg i) hq).2.2.1 (Nat.cast_nonneg M)).trans_eq (by field_simp)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [NeZero M] in
theorem source_product (f : I → ZMod N → ℂ) (hb : 0 ≤ β)
    (hg : ∀ i, ∑ j, ‖g i j‖ ≤ s) (hf : ∀ i, ∑ j, ‖f i j‖ ≤ s)
    (hq : Real.exp ((β/M)*s) - 1 ≤ 1/2) :
    Complex.exp (fieldLog M β g + fieldLog M β f) =
      ∏ i, (zeroMode (β/M) (g i) * zeroMode (β/M) (f i)) ^ M := by
  rw [Complex.exp_add,field_exp g hb hg hq,field_exp f hb hf hq]
  simp only [mul_pow,Finset.prod_mul_distrib]

end
end PolymerGas.Activity
