import PolymerGas.Percolation.NextBit
import PolymerGas.Percolation.Dyadic
import PolymerGas.Percolation.Encoding
import PolymerGas.Percolation.Cube

/-! Sequential sampling with a separate block of fair bits at each site. -/
namespace PolymerGas.Percolation
open scoped Classical
noncomputable section

def draw (r : ℕ) (q : ℝ) (b : Fin r → Bool) : Bool :=
  decide (binaryCode b < cutoff r q)

theorem draw_mono (r : ℕ) (b : Fin r → Bool) : Monotone (fun q => draw r q b) := by
  intro q q' h
  simp only [draw, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun hq => hq.trans_le (cutoff_mono r h)

theorem average_draw (r : ℕ) {q : ℝ} (hq : q ≤ 1) :
    average (fun b : Fin r → Bool => if draw r q b then 1 else 0) = rounded r q := by
  unfold average
  simp only [draw, decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, binary_count r _ (cutoff_le r hq)]
  simp [rounded, div_eq_mul_inv, mul_comm]

variable {I : Type} [Fintype I] [DecidableEq I]

def sample (w : (I → Bool) → ℝ) (r : ℕ) (u : I → Fin r → Bool) :
    List I → Finset I → (I → Bool) → (I → Bool)
  | [], _, z => z
  | j::l, s, z =>
      sample w r u l (insert j s) (Function.update z j (draw r (nextBit w s j z) (u j)))

variable {w : (I → Bool) → ℝ} {r : ℕ} (u : I → Fin r → Bool)

theorem sample_mono (hw : ∀ x, 0 < w x)
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) (l : List I) (s : Finset I) :
    Monotone (sample w r u l s) := by
  induction l generalizing s with
  | nil => exact fun _ _ h => h
  | cons j l ih =>
    intro z z' h
    apply ih (insert j s)
    intro i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self]
      exact draw_mono r (u j) (nextBit_mono hw s j hl h)
    · simpa only [Function.update_of_ne hi] using h i

theorem sample_fixed (l : List I) (s : Finset I) (z : I → Bool) {i : I} (hi : i ∉ l) :
    sample w r u l s z i = z i := by
  induction l generalizing s z with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [sample, ih _ _ hi.2, Function.update_of_ne hi.1]

end
end PolymerGas.Percolation
