import PolymerGas.Activity.FactorLog
import PolymerGas.Activity.TorusCount

/-! An explicit volume bound for the logarithm of the normalization. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {N M D L k : ℕ} [NeZero M] [NeZero L] [NeZero N]
    {β B s : ℝ}
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def factorCost (N D k : ℕ) (β B s : ℝ) :=
  Real.log ((N:ℝ) ^ D.choose (k+2)) + 2^D * (2 * β * B + 6 * β * s)

omit [NeZero N] in
theorem coupling_sum {p : ℤ} (a : (torus (ZMod N) D L).cell p → ℝ)
    (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B) :
    ‖∑ i, a i‖ ≤ 2^D * (L:ℝ)^D * B := by
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => (ha i).1)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ha i).2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (torus_cell_bound N D L p) hB

theorem factor_cost (hb : 0 ≤ β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ B) (hK : ∀ i, 0 ≤ K i ∧ K i ≤ B)
    (hg : ∀ i, ∑ j, ‖g i j‖ ≤ s) (hf : ∀ i, ∑ j, ‖f i j‖ ≤ s)
    (hq : Real.exp ((β/M)*s) - 1 ≤ 1/2) :
    ‖factorLog (torus (ZMod N) D L) k M β J K g f‖ ≤
      factorCost N D k β B s * (L:ℝ)^D := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  have htop : 0 ≤ Real.log ((N:ℝ) ^ D.choose (k+2)) := Real.log_nonneg (one_le_pow₀ hn)
  have ht := le_mul_of_one_le_right htop (one_le_pow₀ (n := D) hl)
  have hc := mul_le_mul_of_nonneg_right (torus_cell_bound N D L ((k:ℤ)+1+1))
    (show 0 ≤ 3 * β * s by positivity)
  have he := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (coupling_sum J hB hJ) (coupling_sum K hB hK))) hb
  rw [factorLog, torus_cohomology, Nat.cast_pow]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,energy]
  have hu := norm_add_le (Real.log ((N:ℝ)^D.choose (k+2))) (β * ((∑ i, J i) + ∑ i, K i))
  rw [Real.norm_of_nonneg htop,norm_mul,Real.norm_of_nonneg hb] at hu
  refine (add_le_add (hu.trans (add_le_add ht he)) ((norm_add_le _ _).trans
    (add_le_add ((field_cost g hb hg hq).trans hc) ((field_cost f hb hf hq).trans hc)))).trans_eq ?_
  unfold factorCost
  ring

end
end PolymerGas.Activity
