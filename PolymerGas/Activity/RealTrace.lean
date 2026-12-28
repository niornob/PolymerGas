import PolymerGas.Activity.RealWeights
import PolymerGas.Activity.FactorLog

/-! The unnormalized trace and its normalization are real when both sources vanish. -/

namespace PolymerGas.Activity
open Gas Quantum Matrix ComplexConjugate
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (k M : ℕ) [NeZero M] (β : ℝ) {s : ℝ}
    (J : X.cell ((k:ℤ)+1) → ℝ) (K : X.cell ((k:ℤ)+1+1+1) → ℝ)
    (g f : X.cell ((k:ℤ)+1+1) → ZMod N → ℂ)

omit [NeZero M] in
theorem real_factorLog :
    conj (factorLog X k M β J K 0 0) = factorLog X k M β J K 0 0 := by
  simp only [factorLog, show (0 : X.cell ((k:ℤ)+1+1) → ZMod N → ℂ) =
    (fun _ => (0 : ZMod N → ℂ)) from rfl, field_zero,add_zero,Complex.conj_ofReal]

theorem real_trace :
    conj (neutralTrace X k M β J K 0 0) = neutralTrace X k M β J K 0 0 := by
  rw [neutralTrace,trace_partition,partition,map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [dotProduct_zero, AddChar.map_zero_eq_one, one_mul, map_mul, map_prod,
    static_W X (k+1) (β/M) K,static_V X (k+1) (β/M) J]

theorem real_gas (hb : 0 ≤ β) :
    conj (neutralGas X k M β J K 0 0) = neutralGas X k M β J K 0 0 := by
  have he := factor_exp X k M β J K 0 0 (s := 0) hb (by simp) (by simp) (by norm_num)
  rw [gas_ratio,← he,map_div₀,real_trace,← Complex.exp_conj,real_factorLog]

end
end PolymerGas.Activity
