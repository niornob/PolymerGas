import PolymerGas.Thermal.ShortScale
import PolymerGas.Activity.Blocks
import PolymerGas.Activity.Region

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Filter

variable {β τ t ε J s : ℝ} {N D L P M m a b : ℕ}

theorem comparison_mesh (ht : 0 < τ) (hb : τ ≤ β) (hm : m = ⌊β/τ⌋₊)
    (hM : m ≤ M) (hl : 8*L < m) :
    0 < M / m ∧ 8*L*(M/m) ≤ M ∧
    τ/2 ≤ ((M/m : ℕ):ℝ)*(β/M) ∧ ((M/m : ℕ):ℝ)*(β/M) ≤ 2*τ := by
  have hp : 0 < m := by omega
  haveI : NeZero m := ⟨hp.ne'⟩
  refine ⟨Nat.div_pos hM hp,
    (Nat.mul_le_mul_right _ hl.le).trans (Nat.mul_div_le M m),?_⟩
  have h : width M m m = M/m := by
    rcases width_eq hM m with he | he
    · exact he
    · have ha := Nat.mod_lt M hp
      unfold width cut
      rw [min_eq_right ha.le,min_eq_right (show M % m ≤ m+1 by omega),Nat.add_mul]
      omega
  subst m
  have ht' := block_duration ht hb hM ⌊β/τ⌋₊
  rw [h] at ht'
  exact ⟨ht'.1,ht'.2.le⟩

theorem extended_resize [NeZero N] (hr : Extended N D P ε J β s)
    (hb : 2 ≤ b) (ht : duration ε J / 2 ≤ a * t) :
    Extended N D P ε J (((b*a:ℕ):ℝ)*t) s := by
  refine { hr with cold := ?_ }
  rw [Nat.cast_mul,mul_assoc]
  have hp := hr.duration_pos
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ a*t by linarith)]

theorem repeated_step {M : ℕ} [NeZero M] (t : ℝ) :
    (M*t : ℝ)/M = t := mul_div_cancel_left₀ _ (NeZero.ne (M:ℝ))

end
end PolymerGas.Thermal
