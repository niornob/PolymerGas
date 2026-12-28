import PolymerGas.Point.Entropy
import PolymerGas.Point.Parameters

/-! Combine the label count, location allowance and exponential cost while retaining the geometric decay in v. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section



theorem factor_split (γ : ℝ) (v k n : ℕ) :
    Real.exp (2 * rootCost γ v k n) = Real.exp (2*γ)^v * Real.exp 2 ^ k * Real.exp 2 ^ n := by
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,rootCost]
  congr 1
  ring

theorem rate_identity (N Δ D v k n : ℕ) (γ η T q w x : ℝ) :
    (((T^(v+k+n) * (1+η)) / η^k) * ((2:ℝ)^Δ)^(k+n) * 2 * (N:ℝ)^(1+2*k+n)) *
      (q^v * w^k * x^n) * (Real.exp (2 * rootCost γ v k n) * ((2:ℝ)^D)^(k+n)) =
    2 * N * (1+η) * vertexRate q γ T ^ v * edgeRate N Δ D T η w ^ k * faceRate N Δ D T x ^ n := by
  rw [factor_split]
  simp only [vertexRate,edgeRate,faceRate,pow_add,pow_mul,pow_one,mul_pow,div_eq_mul_inv]
  ring

theorem tilted_cost {Δ : ℕ} (N D v k n : ℕ) (γ : ℝ) {η T q w x : ℝ}
    (he : 0 < η) (ht : (1+η)^Δ = T) (hq : 0 ≤ q) (hw : 0 ≤ w) (hx : 0 ≤ x) :
    (rootCount N Δ v k n : ℝ) * (q^v * w^k * x^n) * rootFactor D γ v k n ≤
      2 * N * (1+η) * vertexRate q γ T ^ v * edgeRate N Δ D T η w ^ k * faceRate N Δ D T x ^ n := by
  rw [← rate_identity,rootFactor]
  have ht' : 0 ≤ T := ht ▸ pow_nonneg (by positivity) _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (root_count_tilt he ht N v k n) (by positivity))
    (mul_le_mul_of_nonneg_left (root_location D k n) (by positivity)) (by positivity) (by positivity)

end
end PolymerGas.Point
