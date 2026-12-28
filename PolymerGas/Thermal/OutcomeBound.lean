import PolymerGas.Thermal.Uncertainty
import PolymerGas.Thermal.ReadingFamily

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum
variable {I : Type} [Fintype I] [DecidableEq I] {N b : ℕ} [NeZero N]
    {R : Finset I → Finset I} {Q ρ : Op N I}

def outcomeCap (N : ℕ) : ℝ := (1 + (Real.sqrt N)⁻¹)/2

omit [NeZero N] in
theorem outcomeCap_lt (hN : 2 ≤ N) : outcomeCap N < 1 := by
  have hn : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hs : 1 < Real.sqrt N := by simpa using Real.sqrt_lt_sqrt zero_le_one hn
  unfold outcomeCap
  linarith [inv_lt_one_of_one_lt₀ hs]

/-- Select one entire family. The choice may depend on the input state. -/
theorem bounded_family (hp : HasReadings b R Q) (hρ : Density ρ) :
    ∃ T : Fin b → Op N I, ReadingFamily R Q T ∧
      ∀ i, ∀ j : ZMod N, outcomeProb ρ (T i) j ≤ outcomeCap N := by
  obtain ⟨U,V,hu,hv,hw⟩ := hp
  by_cases hh : ∀ i, ∀ j : ZMod N, outcomeProb ρ (U i) j ≤ outcomeCap N
  · exact ⟨U,hu,hh⟩
  push Not at hh
  obtain ⟨i,j,hi⟩ := hh
  refine ⟨V,hv,fun l k => ?_⟩
  have hm := outcome_uncertainty hρ (hu.1 i).2 (hv.1 l).2 (hu.1 i).1 (hv.1 l).1
    (hw i l) j k
  unfold outcomeCap at *
  linarith

theorem unanimous_sum {T : Fin (b+1) → Op N I} (ht : ReadingFamily R Q T)
    (hρ : Density ρ) (hh : ∀ i, ∀ j : ZMod N, outcomeProb ρ (T i) j ≤ outcomeCap N) :
    (∑ j : ZMod N, ∏ i, outcomeProb ρ (T i) j) ≤ outcomeCap N ^ b := by
  calc
    _ ≤ ∑ j : ZMod N, outcomeProb ρ (T 0) j * outcomeCap N ^ b := by
      apply Finset.sum_le_sum
      intro j _
      rw [Fin.prod_univ_succ]
      have hn (i) := outcome_nonneg hρ (ht.1 i).2 (ht.1 i).1 j
      refine mul_le_mul_of_nonneg_left ?_ (hn 0)
      have hm := Finset.prod_le_prod (s := Finset.univ) (fun i : Fin b => fun _ => hn i.succ)
        (fun i _ => hh i.succ j)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hm
    _ = _ := by rw [← Finset.sum_mul,outcome_sum hρ,one_mul]

end
end PolymerGas.Thermal
