import PolymerGas.Thermal.ClosedCut
import PolymerGas.Pressure.Deletion
import PolymerGas.Activity.ZeroFactors

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Duality Spacetime Gas Activity Pressure
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} {p : ℕ}

theorem real_coeff_nonzero (t : ℝ) (g : ZMod N → ℂ)
    (hg : ∀ j, starRingEnd ℂ (g j) = g (-j)) :
    coeff (Vpar t g) 0 ≠ 0 := by
  rw [coeff_mean]
  refine mul_ne_zero (inv_ne_zero (NeZero.ne (N:ℂ))) ?_
  simp only [zero_mul,AddChar.map_zero_eq_one,one_mul]
  have h : 0 < (∑ j, Vpar t g j).re := by
    rw [Complex.re_sum]
    refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp (real_modes g hg j)
    rw [Vpar,hr,← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_re]
    exact Real.exp_pos _
  exact fun he => h.ne' (by rw [he]; rfl)

def Slice.good (S : Slice X p) : Prop :=
  (∀ c, S.plaquette c 0 ≠ 0) ∧ (∀ b, S.link b 0 ≠ 0) ∧
  (∀ b, Fourier.transform N (S.clock b) 0 ≠ 0) ∧ ∀ a, Fourier.transform N (S.star a) 0 ≠ 0

variable (u : HermitianData X p)

theorem ordinary_good (t z : ℝ) :
    (ordinary X p u.J u.K u.g u.f t z).good := by
  refine ⟨fun _ => Complex.exp_ne_zero _,fun b => ?_,fun b => ?_,fun a => (vertical_zero _ _).2⟩
  · simp only [ordinary,source_zero_factor]
    exact real_coeff_nonzero t _ (u.shift b)
  · exact (coeff_ne_zero _).mp (real_coeff_nonzero z _ (u.clock b))

theorem insertion_good (t : ℝ) :
    (insertion X p u.K u.f t (fun _ _ => 1) (fun _ _ => 1)).good := by
  refine ⟨fun _ => mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero,fun b => ?_,
    fun b => ?_,fun a => ?_⟩
  · simp only [insertion,source_zero_factor]
    exact real_coeff_nonzero 0 0 (by simp)
  · simp only [insertion,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_div]
    exact (coeff_ne_zero _).mp (real_coeff_nonzero (t/2) _ (u.clock b))
  · simp only [insertion]
    have h := event_fourier (N := N) (fun _ => 1) 0
    rw [neg_zero] at h
    rw [h]
    exact div_ne_zero one_ne_zero (root_ne N)

theorem unmarked_regular (t : ℝ) (n : ℕ) :
    RegularGrid (unmarked X p u.J u.K u.g u.f t n) := by
  have hh (i : ZMod (n+2)) : (unmarked X p u.J u.K u.g u.f t n i).good := by
    unfold unmarked measured refineCircle
    split
    · exact insertion_good u t
    split
    · rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_div]
      exact ordinary_good u t (t/2)
    · exact ordinary_good u t t
  constructor
  · rintro (⟨i,c⟩|⟨i,b⟩)
    · exact (hh i).1 c
    · exact (hh i).2.1 b
  · rintro (⟨i,b⟩|⟨i,a⟩)
    · exact (hh i).2.2.1 b
    · exact (hh i).2.2.2 a

end
end PolymerGas.Thermal
