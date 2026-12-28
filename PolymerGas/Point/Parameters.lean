import PolymerGas.Point.Ratio

/-! The vertex tilt preserves geometric decay even when the star ratio is arbitrarily close to one. -/

namespace PolymerGas.Point
open scoped Classical
noncomputable section



def gamma (q : ℝ) := min 1 (-Real.log q / 8)
def tilt (q : ℝ) := min 2 (q ^ (-(1:ℝ)/4))
def eta (Δ : ℕ) (q : ℝ) := tilt q ^ ((1:ℝ)/Δ) - 1
def vertexRate (q γ T : ℝ) := q * Real.exp (2*γ) * T
def edgeRate (N Δ D : ℕ) (T η w : ℝ) :=
  (2:ℝ)^(Δ+D) * (N:ℝ)^2 * Real.exp 2 * T * w / η
def faceRate (N Δ D : ℕ) (T x : ℝ) :=
  (2:ℝ)^(Δ+D) * N * Real.exp 2 * T * x
def rootCost (γ : ℝ) (v k n : ℕ) := γ*v + k + n
def rootFactor (D : ℕ) (γ : ℝ) (v k n : ℕ) :=
  Real.exp (2 * rootCost γ v k n) * (1 + (k:ℝ) + n)^D

theorem ratio_strict {N : ℕ} [NeZero N] {β B : ℝ} (hb : 0 < β) (hB : 0 < B) :
    0 < ratio N β B ∧ ratio N β B < 1 := by
  refine ⟨?_,(ratio_range hb.le hB.le).2⟩
  have he := Real.one_lt_exp_iff.mpr (mul_pos hb hB)
  exact div_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])

theorem tilt_range {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    0 < gamma q ∧ gamma q ≤ 1 ∧ 1 < tilt q ∧ tilt q ≤ 2 := by
  have hn := Real.log_neg hq hl
  refine ⟨lt_min zero_lt_one (by linarith),min_le_left _ _,lt_min (by norm_num) ?_,min_le_left _ _⟩
  rw [Real.rpow_def_of_pos hq,Real.one_lt_exp_iff]
  linarith

theorem eta_power {q : ℝ} (hq : 0 < q) (hl : q < 1) {Δ : ℕ} (hd : 0 < Δ) :
    0 < eta Δ q ∧ (1+eta Δ q)^Δ = tilt q := by
  have ht := (tilt_range hq hl).2.2.1
  have ht' : 0 < tilt q := by linarith
  have hΔ : (0:ℝ) < Δ := by exact_mod_cast hd
  rw [eta,Real.rpow_def_of_pos ht']
  constructor
  · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (Real.log_pos ht) (by positivity)))
  · rw [add_sub_cancel,← Real.exp_nat_mul,← Real.exp_log ht']
    congr 1
    rw [Real.log_exp]
    field_simp

theorem vertex_decay {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    0 < vertexRate q (gamma q) (tilt q) ∧ vertexRate q (gamma q) (tilt q) < 1 := by
  have ht := (tilt_range hq hl).2.2.1
  have hh : 0 < tilt q := by linarith
  refine ⟨mul_pos (mul_pos hq (Real.exp_pos _)) hh,?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  rw [Real.rpow_def_of_pos hq]
  conv_lhs => lhs; lhs; rw [← Real.exp_log hq]
  rw [← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
  have hg : gamma q ≤ -Real.log q / 8 := min_le_right _ _
  linarith [Real.log_neg hq hl]

end
end PolymerGas.Point
