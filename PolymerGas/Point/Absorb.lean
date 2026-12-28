import PolymerGas.Point.Face

namespace PolymerGas.Point

theorem absorb_faces {q u x : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) (hx : 0 < x)
    (hx' : x ≤ 1) (v k f c : ℕ) :
    q^v * u^k * x^(f-c*k) ≤ q^v * (u * (x^c)⁻¹)^k * x^f := by
  have hnat : f ≤ f - c*k + c*k := by omega
  have hpow : x ^ (f - c*k + c*k) ≤ x ^ f :=
    pow_le_pow_of_le_one hx.le hx' hnat
  have hcancel : x ^ (f-c*k) ≤ x ^ f * (x ^ (c*k))⁻¹ := by
    have hp : 0 < x ^ (c*k) := pow_pos hx _
    rw [pow_add] at hpow
    calc
      x ^ (f-c*k) = (x ^ (f-c*k) * x ^ (c*k)) * (x ^ (c*k))⁻¹ := by field_simp
      _ ≤ x ^ f * (x ^ (c*k))⁻¹ := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hp.le)
  rw [mul_pow, inv_pow, ← pow_mul]
  have hscale : 0 ≤ q^v * u^k := mul_nonneg (pow_nonneg hq _) (pow_nonneg hu _)
  calc
    q^v * u^k * x^(f-c*k) ≤ q^v * u^k * (x^f * (x^(c*k))⁻¹) :=
      mul_le_mul_of_nonneg_left hcancel hscale
    _ = q^v * (u^k * (x^(c*k))⁻¹) * x^f := by ring

end PolymerGas.Point
