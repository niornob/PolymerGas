import PolymerGas.Point.Active
import PolymerGas.Activity.Horizontal

/-! Edge histories keep both kinds of source in time order. Power is the coefficient index, so the physical Weyl exponent has the opposite sign. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M]

abbrev Slots (M : ℕ) := ZMod M ⊕ ZMod M
abbrev EdgeHistory (N M : ℕ) := Slots M → Insertion N

def shiftPower (u : EdgeHistory N M) := ∑ i : ZMod M, -power (u (.inl i))
def clockPower (u : EdgeHistory N M) := ∑ i : ZMod M, -power (u (.inr i))

def sources (M : ℕ) (g f : ZMod N → ℂ) : Slots M → ZMod N → ℂ :=
  Sum.elim (fun _ => g) (fun _ => f)

def edgeWeight (β : ℝ) (g f : ZMod N → ℂ) (u : EdgeHistory N M) :=
  history (β/M) (sources M g f) u

omit [NeZero N] in
theorem inactive_powers :
    shiftPower (emptyHistory (Slots M) N) = 0 ∧ clockPower (emptyHistory (Slots M) N) = 0 := by
  simp [shiftPower,clockPower,power,emptyHistory]

theorem active_edge (β : ℝ) (g f : ZMod N → ℂ) {s : ℝ} (hb : 0 ≤ β)
    (hg : g 0 = 0) (hf : f 0 = 0)
    (hs : ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g j‖ + ‖f j‖) ≤ s) :
    (∑ u ∈ Finset.univ.erase (emptyHistory (Slots M) N), ‖edgeWeight β g f u‖) ≤
      Real.exp (β*s) - 1 := by
  refine (active_mass (β/M) (sources M g f) (by positivity)).trans ?_
  refine sub_le_sub (Real.exp_le_exp.mpr ?_) le_rfl
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),hg,hf,norm_zero,add_zero,sub_zero,
    Finset.sum_add_distrib] at hs
  rw [Fintype.sum_sum_type]
  simp only [sources, Sum.elim_inl, Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [← mul_add,← mul_assoc,div_mul_cancel₀ _ hm]
  exact mul_le_mul_of_nonneg_left hs hb

omit [NeZero M] in
theorem group_power (t : ℂ) (g : ZMod N → ℂ) (b : ZMod N) :
    (∑ u : Insertion N, if power u = b then amplitude t g u else 0) =
      Gas.coeff (Vpar t g) b := by
  rw [Fintype.sum_option]
  simp [power,amplitude,delta,eq_comm]

omit [NeZero M] in
theorem shift_insertions (t : ℂ) (g : ZMod N → ℂ) (d y : ZMod N) :
    Wperp 0 t g (d + (-1 : ZMod N)^(0+1) * y) =
      ∑ u : Insertion N, if -power u - d = -y then amplitude t g u else 0 := by
  rw [Activity.Wperp_coeff,← group_power]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  apply propext
  simp only [zero_add,pow_one,neg_one_mul]
  constructor <;> intro he <;> linear_combination -he

end
end PolymerGas.Point
