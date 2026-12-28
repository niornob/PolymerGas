import PolymerGas.Activity.FiniteLog

/-! Pressure and the uniform lower bound on the modulus of the finite trace. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {ε β Jmin s : ℝ} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def reduced (T : TimeBlocks M m) (β : ℝ) :=
  traceLog h J K f g T β / (L:ℂ)^D

theorem reduced_mul (T : TimeBlocks M m) (β : ℝ) :
    (L:ℂ)^D * reduced h J K f g T β = traceLog h J K f g T β := by
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [reduced,mul_div_cancel₀ _ (pow_ne_zero _ hn)]

theorem density_control {B : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hm : m = ⌊β / duration ε Jmin⌋₊) (hM : m ≤ M)
    (hJ : ∀ a, Jmin ≤ J a) (hK : ∀ a, Jmin ≤ K a)
    (hf : ∀ c, f c 0 = 0) (hg : ∀ c, g c 0 = 0)
    (hs : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s)
    (hB : Jmin ≤ B) (hJB : ∀ a, J a ≤ B) (hKB : ∀ a, K a ≤ B)
    (hL : errorBound D m L ≤ 1 / 2) :
    let T := TimeBlocks.balanced M m hM
    let P := reduced h J K f g T β
    let C := pressureCost N D k m β B s
    let Z := neutralTrace (torus (ZMod N) D L) k M β J K g f
    Complex.exp ((L:ℂ)^D * P) = Z ∧ ‖P‖ ≤ C ∧ Real.exp (-(C * (L:ℝ)^D)) ≤ ‖Z‖ := by
  have he := (finite_log h J K f g hr hm hM hJ hK hf hg hs hL).1
  have hc := trace_log_bound h J K f g hr hm hM hJ hK hf hg hs hB hJB hKB hL
  refine ⟨by rw [reduced_mul,he],?_,?_⟩
  · rw [reduced,norm_div,norm_pow,Complex.norm_natCast]
    have hp : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
    exact (div_le_iff₀ (pow_pos hp _)).mpr hc
  · rw [← he,Complex.norm_exp,Real.exp_le_exp]
    exact (neg_le_neg hc).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))

end
end PolymerGas.Activity
