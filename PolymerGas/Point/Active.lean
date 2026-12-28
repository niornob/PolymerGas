import PolymerGas.Activity.Taylor

/-! Regroup positive Taylor orders at each source insertion by net power. An active insertion with net power zero is kept separate from inactivity. -/

namespace PolymerGas.Point
open ZMod Quantum Gas
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

abbrev Insertion (N : ℕ) := Option (ZMod N)

def power (u : Insertion N) : ZMod N := u.getD 0

def amplitude (t : ℂ) (g : ZMod N → ℂ) : Insertion N → ℂ
  | none => 1
  | some e => coeff (Vpar t g) e - delta e

theorem positive_orders (t : ℂ) (g : ZMod N → ℂ) (e : ZMod N) :
    HasSum (fun n : ℕ => coeff (fun x => (t * modes g x) ^ (n+1)) e / (n+1).factorial)
      (amplitude t g (some e)) := Activity.coeff_tail g t e

theorem insertion_sum (t : ℂ) (g : ZMod N → ℂ) (x : ZMod N) :
    (∑ u : Insertion N, amplitude t g u * stdAddChar (-x * power u)) = Vpar t g x := by
  rw [Fintype.sum_option, electric_raw (Vpar t g) x]
  simp only [amplitude,power,Option.getD_none,Option.getD_some,mul_zero,
    AddChar.map_zero_eq_one,one_mul,sub_mul,Finset.sum_sub_distrib]
  have h : (∑ e : ZMod N, delta e * stdAddChar (-x*e)) = 1 := by simp [delta]
  rw [h,add_sub_cancel]

theorem insertion_mass (t : ℝ) (g : ZMod N → ℂ) (ht : 0 ≤ t) :
    (∑ u : Insertion N, ‖amplitude t g u‖) ≤ Real.exp (t * ∑ j, ‖g j‖) := by
  have h := Activity.coeff_error g (t:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg ht] at h
  rw [Fintype.sum_option]
  simp only [amplitude,norm_one]
  linarith

variable {I : Type} [Fintype I] (t : ℝ) (g : I → ZMod N → ℂ)

def history (u : I → Insertion N) := ∏ i, amplitude t (g i) (u i)

def emptyHistory (I : Type) (N : ℕ) : I → Insertion N := fun _ => none

theorem active_mass [DecidableEq I] (ht : 0 ≤ t) :
    (∑ u ∈ Finset.univ.erase (emptyHistory I N), ‖history t g u‖) ≤
      Real.exp (t * ∑ i, ∑ j, ‖g i j‖) - 1 := by
  have he : history t g (emptyHistory I N) = 1 := by simp [history,emptyHistory,amplitude]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),he,norm_one]
  refine sub_le_sub ?_ le_rfl
  simp only [history,norm_prod]
  rw [← Fintype.prod_sum (fun i a => ‖amplitude t (g i) a‖), Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod (by intros; positivity) (fun i _ => insertion_mass t (g i) ht)

end
end PolymerGas.Point
