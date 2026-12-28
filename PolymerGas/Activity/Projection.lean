import PolymerGas.Activity.MarkedChange
import PolymerGas.Activity.LargeMass
import PolymerGas.Cluster.Projection

/-! A uniform finite-volume test for the sum over large families.
Their amplitudes may vanish or carry any phase. -/

namespace PolymerGas.Activity
open Cubical Cluster Filter
open scoped Classical Topology
noncomputable section

def errorBound (D m L : ℕ) := Real.exp (2 * largeCost D m L) - 1

theorem errorBound_zero (D m : ℕ) : Tendsto (errorBound D m) atTop (𝓝 0) := by
  have he := ((largeCost_zero D m).const_mul 2).rexp.sub_const 1
  simpa only [mul_zero,Real.exp_zero,sub_self] using he

theorem eventually_small (D m : ℕ) : ∀ᶠ L in atTop, errorBound D m L < 1 / 2 :=
  (errorBound_zero D m).eventually (gt_mem_nhds (by norm_num))

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (z : Electric T N D L p → ℂ) (v : Magnetic T N D L q → ℂ)
    [Fintype (Electric T N D L p)] [Fintype (Magnetic T N D L q)]
    {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D)
    (he : RootBound supp z D b) (hm : RootBound supp v D b)

private theorem subfamily {I : Type} {S s : Finset I}
    (hs : s ∈ S.powerset.erase ∅) : s ⊆ S :=
  Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2

include hb ht he hm in
theorem projected_control (S : Finset (Test N M D L p q))
    (w : Test N M D L p q → ℂ) (c : Finset (Test N M D L p q) → ℂ)
    (hc : ∀ s ⊆ S, ‖c s‖ ≤ ∏ i ∈ s, ‖w i‖)
    (hc₀ : c ∅ = 1)
    (hmass : ∑ i ∈ S, ‖w i‖ * Real.exp (testSize T i) ≤ 2 * largeCost D m L)
    (hL : errorBound D m L ≤ 1 / 2) :
    let K := pairKernel h hp T N L
    let u := Sum.elim z v
    let f := familyMultiplier (T := T) h hp hq
    let R := remainder K u S c f
    ‖R‖ ≤ errorBound D m L ∧ Summable (fun n => ‖logTerm R n‖) ∧
      HasSum (logTerm R) (Complex.log (1 + R)) ∧ ‖Complex.log (1 + R)‖ ≤ 2 * ‖R‖ ∧
      Complex.exp (clusterLog K u + Complex.log (1 + R)) = projected K u S c f ∧
      projected K u S c f ≠ 0 := by
  have ha : Cluster.allowance S (fun i => ‖w i‖) (testSize T) ≤ errorBound D m L :=
    sub_le_sub (Real.exp_le_exp.mpr hmass) le_rfl
  have hk := rooted_kp h hp hq z v hb ht he hm
  obtain ⟨_,hr,hr',hl⟩ := quantum_projection (pairKernel h hp T N L) (Sum.elim z v)
    (Sum.elim siteSize siteSize) S (fun i => ‖w i‖) (testSize T) c (familyMultiplier h hp hq)
    (mixed_symm _ _ _ separated_symm separated_symm)
    (mixed_bound _ _ _ (fun x y => (pairPhase_norm h hp x y).le)) hk
    (fun _ _ => norm_nonneg _)
    (fun s hs => hc s (subfamily hs))
    (fun s _ => family_norm h hp hq s)
    (fun s _ => marked_change h hp hq z v hb ht he hm s)
    hc₀ (fun _ => Finset.prod_empty) (ha.trans hL)
  exact ⟨hr.trans (hr'.trans ha),hl⟩

end
end PolymerGas.Activity
