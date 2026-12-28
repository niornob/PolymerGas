import PolymerGas.Activity.TotalPhase
import PolymerGas.Activity.PhaseProduct

/-! Four canonical factors, with exclusion recorded in each small multiplier. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (S : Finset (Spacetime.Col (torus (ZMod N) D L) (p+1) M))
    (V : Finset (Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M))
    (s : Little (primalGrid (ZMod N) D L) T false p)
    (t : Little (orientedGrid (ZMod N) D L) T true q)

set_option maxHeartbeats 600000 in
theorem phase_factors (hS : S ⊆ large (primalGrid (ZMod N) D L) T false p)
    (hV : V ⊆ large (orientedGrid (ZMod N) D L) T true q) :
    totalPhase h (joined S s) (joined V t) *
        (∏ i ∈ s.val, ∏ x ∈ S, exclude x i) * (∏ j ∈ t.val, ∏ y ∈ V, exclude y j) =
      totalPhase h S V *
        (∏ i ∈ s.val, familyMultiplier (T := T) h hp hq (S.disjSum V) (.inl i)) *
        (∏ j ∈ t.val, familyMultiplier (T := T) h hp hq (S.disjSum V) (.inr j)) *
        ∏ i ∈ s.val, ∏ j ∈ t.val, pairPhase h hp i j := by
  let Y := productDual (torus (ZMod N) D L) M
  have hj : totalPhase h (joined S s) (joined V t) =
      neutral Y p ((∑ y ∈ V, unpair h y : Y.Col (p+1+1)) +
        (∑ j ∈ t.val, dualBd h hq j).val.val)
        ((∑ x ∈ S, x : (product (torus (ZMod N) D L) M).Col (p+1)) +
        (∑ i ∈ s.val, primalBd hp i).val.val) := by
    rw [totalPhase,joined_sum hV t (unpair h),joined_sum hS s (fun x => x),primal_sum,dual_sum]
  rw [hj]
  by_cases hn : totalPhase h S V = 0
  · rw [neutral_shift Y p _ _ (∑ j ∈ t.val, dualBd h hq j) (∑ i ∈ s.val, primalBd hp i) hn,hn]
    simp
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := neutral_support Y p _ _ hn
  simp_rw [family_electric h hp hq S V _ a ha,family_magnetic h hp hq S V _ b hb,
    pairPhase_canonical h hp hq,Finset.prod_mul_distrib]
  unfold totalPhase
  rw [← ha,← hb,neutral_exact]
  have hx := split_character (Y.intersections p).canonicalBilin b a
    (primalBd (T := T) hp) (dualBd (T := T) h hq) s.val t.val
  have he := neutral_exact Y p (a + ∑ j ∈ t.val, dualBd h hq j)
    (b + ∑ i ∈ s.val, primalBd hp i)
  have he' := he.trans hx
  erw [he']
  simp only [Intersections.canonicalBilin,LinearMap.mk₂_apply]
  dsimp only [Y]
  ring

end
end PolymerGas.Activity
