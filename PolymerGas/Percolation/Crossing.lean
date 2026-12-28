import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A cutoff may depend on the prefix. Count the changing inputs before
averaging over prefixes, retaining the same future random bits in both branches. -/
namespace PolymerGas.Percolation
noncomputable section

variable {B : Type} [Fintype B]

def crossing (code : B → ℕ) (flip : B → B) (cut : ℕ) : Finset B :=
  Finset.univ.filter (fun b => decide (code b < cut) ≠ decide (code (flip b) < cut))

/-- All crossings start within one bit weight of the cutoff. The cutoff
may even describe a constant comparison. -/
theorem crossing_card (code : B → ℕ) (flip : B → B) (cut d : ℕ)
    (hinj : Function.Injective code)
    (hd : ∀ b, code (flip b) ≤ code b + d ∧ code b ≤ code (flip b) + d) :
    (crossing code flip cut).card ≤ 2 * d := by
  have h : Set.MapsTo code (crossing code flip cut) (Finset.Ico (cut - d) (cut + d)) := by
    intro b hb
    have hn := (Finset.mem_filter.mp hb).2
    have hstep := hd b
    change code b ∈ Finset.Ico (cut - d) (cut + d)
    apply Finset.mem_Ico.mpr
    by_cases h : code b < cut <;> by_cases k : code (flip b) < cut <;>
      simp [h,k] at hn <;> omega
  apply (Finset.card_le_card_of_injOn code h hinj.injOn).trans
  rw [Nat.card_Ico]
  omega

variable {Z T : Type} [Fintype Z] [Fintype T]

/-- Average over a fresh uniform block B, an independent future T and
an arbitrary prefix Z. Monotonicity is needed only for the forced outcomes.
No lower bound on a rounded transition probability is required. -/
theorem block_flip_bound [Nonempty B] (code : B → ℕ) (flip : B → B) (cut : Z → ℕ)
    (d : ℕ) (hinj : Function.Injective code)
    (hd : ∀ b, code (flip b) ≤ code b + d ∧ code b ≤ code (flip b) + d)
    (p : Z → ℝ) (q : T → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (F : Z → Bool → T → ℝ) (hF : ∀ z t, F z false t ≤ F z true t) :
    (∑ z, p z * ((∑ b, ∑ t, q t *
      |F z (decide (code b < cut z)) t - F z (decide (code (flip b) < cut z)) t|) /
        Fintype.card B)) ≤
    ((2 * d : ℕ) : ℝ) / Fintype.card B *
      ∑ z, p z * ∑ t, q t * (F z true t - F z false t) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [mul_left_comm _ (p z)]
  apply mul_le_mul_of_nonneg_left _ (hp z)
  let D := ∑ t, q t * (F z true t - F z false t)
  have hD : 0 ≤ D := Finset.sum_nonneg fun t _ =>
    mul_nonneg (hq t) (sub_nonneg.mpr (hF z t))
  have he (a b : Bool) : (∑ t, q t * |F z a t - F z b t|) =
      if a ≠ b then D else 0 := by
    have hab (t : T) : |F z false t - F z true t| = F z true t - F z false t := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF z t))]
    cases a <;> cases b <;> simp [D, hab, abs_of_nonneg (sub_nonneg.mpr (hF z _))]
  simp only [he]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (crossing_card code flip (cut z) d hinj hd)) hD)
    (Nat.cast_nonneg _)

end
end PolymerGas.Percolation
