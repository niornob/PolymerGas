import PolymerGas.Activity.Fixed
import PolymerGas.Activity.Regroup
import PolymerGas.Activity.Suppression
import PolymerGas.Activity.Projection

/-! Exact large-family projection, independently of any convergence criterion. -/

namespace PolymerGas.Activity
open Cubical Spacetime Cluster
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (z : Spacetime.Col (torus (ZMod N) D L) (p+1) M → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M → ℂ)

def smallWeights (T : TimeBlocks M m) : Labels T N D L p q → ℂ :=
  Sum.elim (fun x => z x.val) (fun y => v y.val)

set_option maxHeartbeats 450000 in
private theorem fixed_sum (T : TimeBlocks M m)
    (S : Finset (Spacetime.Col (torus (ZMod N) D L) (p+1) M))
    (V : Finset (Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M))
    (hS : S ⊆ large (primalGrid (ZMod N) D L) T false p)
    (hV : V ⊆ large (orientedGrid (ZMod N) D L) T true q) :
    (∑ s : Little (primalGrid (ZMod N) D L) T false p,
      ∑ t : Little (orientedGrid (ZMod N) D L) T true q, valid h z v (joined S s) (joined V t) T) =
      amplitude h z v T (S.disjSum V) * Cluster.partition (pairKernel h hp T N L)
        (change (smallWeights z v T) (familyMultiplier h hp hq (S.disjSum V))) := by
  let K := pairKernel h hp T N L
  let c := amplitude h z v T
  let g := familyMultiplier (T := T) (N := N) (L := L) h hp hq
  let w := smallWeights z v T
  let f := g (S.disjSum V)
  let a := fun i : Electric T N D L p => f (.inl i) * z i.val
  let b := fun j : Magnetic T N D L q => f (.inr j) * v j.val
  have he : change w f = Sum.elim a b := by
    funext x
    cases x <;> rfl
  have eq := (congrArg (Cluster.partition K) he).trans (small_partition h hp a b)
  refine Eq.trans ?_ (congrArg (c (S.disjSum V) * ·) eq).symm
  exact double_congr fun s t => fixed_term h hp hq z v S V s t hS hV

set_option maxHeartbeats 1000000 in
theorem full_projection (T : TimeBlocks M m) :
    fullGas h z v T =
      projected (pairKernel h hp T N L) (smallWeights z v T) (tests T N D L p q)
        (amplitude h z v T) (familyMultiplier h hp hq) := by
  refine (split_gas h z v T).trans ?_
  let K := pairKernel h hp T N L
  let c := amplitude h z v T
  let g := familyMultiplier (T := T) (N := N) (L := L) h hp hq
  let w := smallWeights z v T
  refine Eq.trans ?_ (powerset_disjSum (large (primalGrid (ZMod N) D L) T false p)
    (large (orientedGrid (ZMod N) D L) T true q)
    (fun U => c U * Cluster.partition K (change w (g U)))).symm
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun V hV => ?_
  exact fixed_sum h hp hq z v T S V (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hV)

end
end PolymerGas.Activity
