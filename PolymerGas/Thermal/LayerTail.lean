import PolymerGas.Activity.Total

namespace PolymerGas.Thermal
open PolymerGas.Activity

theorem layer_tail {D : ℕ} {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D) (n : ℕ) :
    Summable (fun j : ℕ => (b * Real.exp 1 ^ 2) * ratio D b ^ (n+j)) ∧
      (∑' j : ℕ, (b * Real.exp 1 ^ 2) * ratio D b ^ (n+j)) ≤ ratio D b ^ n := by
  obtain ⟨hq0, hq1, hc⟩ := ratio_bound D hb ht
  let c := b * Real.exp 1 ^ 2
  let q := ratio D b
  have hg := hasSum_geometric_of_lt_one hq0.le hq1
  have hseries := hg.mul_right (c * q ^ n)
  have hsum : Summable (fun j : ℕ => c * q ^ (n+j)) := by
    apply hseries.summable.congr
    intro j
    dsimp [c, q]
    rw [pow_add]
    ring
  have hval : (∑' j : ℕ, c * q ^ (n+j)) = c * q ^ n / (1-q) := by
    calc
      _ = ∑' j : ℕ, q ^ j * (c * q ^ n) := by
        apply tsum_congr
        intro j
        dsimp [c, q]
        rw [pow_add]
        ring
      _ = (1 / (1-q)) * (c * q ^ n) := by
        simpa [q, div_eq_mul_inv] using hseries.tsum_eq
      _ = c * q ^ n / (1-q) := by ring
  refine ⟨?_, ?_⟩
  · apply hsum.congr
    intro j
    dsimp [c, q]
  · rw [hval]
    have hden : 0 < 1-q := by linarith
    rw [div_le_iff₀ hden]
    have hn : 0 ≤ q ^ n := pow_nonneg hq0.le n
    nlinarith [mul_le_mul_of_nonneg_right hc hn]

end PolymerGas.Thermal
