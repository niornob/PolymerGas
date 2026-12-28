import PolymerGas.Activity.SplitGas
import PolymerGas.Activity.PhaseFactors

/-! For each pair of large subsets and each compatible pair of small
families, expand the weight with no division by an activity or a phase. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (z : Spacetime.Col (torus (ZMod N) D L) (p+1) M → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M → ℂ)

variable (S : Finset (Spacetime.Col (torus (ZMod N) D L) (p+1) M))
    (V : Finset (Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M))
    (s : Little (primalGrid (ZMod N) D L) T false p)
    (t : Little (orientedGrid (ZMod N) D L) T true q)

set_option maxHeartbeats 600000 in
theorem fixed_term (hS : S ⊆ large (primalGrid (ZMod N) D L) T false p)
    (hV : V ⊆ large (orientedGrid (ZMod N) D L) T true q) :
    valid h z v (joined S s) (joined V t) T =
      amplitude h z v T (S.disjSum V) *
        ((∏ i ∈ s.val, familyMultiplier (T := T) h hp hq (S.disjSum V) (.inl i) * z i.val) *
         (∏ j ∈ t.val, familyMultiplier (T := T) h hp hq (S.disjSum V) (.inr j) * v j.val) *
         ∏ i ∈ s.val, ∏ j ∈ t.val, pairPhase h hp i j) := by
  simp only [valid,joined_iff hS,joined_iff hV,amplitude,Finset.toLeft_disjSum,Finset.toRight_disjSum]
  by_cases he : Good (Apart (primalGrid (ZMod N) D L) T false p) S
  · by_cases hm : Good (Apart (orientedGrid (ZMod N) D L) T true q) V
    · simp only [iff_true_intro he,iff_true_intro hm,true_and,if_true,contribution,joined_prod hS,joined_prod hV,
        Finset.prod_mul_distrib]
      have hh := phase_factors h hp hq S V s t hS hV
      rw [cross_product,cross_product] at hh
      by_cases ha : Clear S s <;> by_cases hb : Clear V t <;>
        simp only [ha,hb,if_true,if_false,mul_one,mul_zero] at hh ⊢ <;>
        linear_combination (∏ x ∈ S, z x) * (∏ y ∈ V, v y) * (∏ i ∈ s.val, z i.val) *
          (∏ j ∈ t.val, v j.val) * hh
    · simp [iff_false_intro hm]
  · simp [iff_false_intro he]

end
end PolymerGas.Activity
