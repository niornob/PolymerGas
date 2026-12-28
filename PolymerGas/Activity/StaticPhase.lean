import PolymerGas.Activity.FlatSlices
import PolymerGas.Activity.PairPhase

/-! A coboundary with no slab entries admits a time-independent primitive with no slab entries. -/

namespace PolymerGas.Activity
open Cubical Spacetime Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero M] (X : Cellular (ZMod N)) (p : ℤ)

theorem horizontal_primitive (u : Spacetime.Col X p M) (y : Spacetime.Col X (p+1) M)
    (hy : (product X M).d p u = y)
    (hs : ∀ i c, y (.inr (i,c)) = 0) :
    ∃ a : X.Col (p+1), (product X M).d p (assemble X p M (fun _ => a,fun _ => 0)) = y := by
  let f := fun i b => y (.inl (i,b))
  have hd : (product X M).d (p+1) y = 0 := by
    rw [← hy]
    exact (product X M).d_d _ _
  have he : assemble X (p+1) M (f,fun _ => 0) = y := by
    funext c
    rcases c with ⟨i,b⟩|⟨i,b⟩
    · rfl
    · exact (hs i b).symm
  rw [← he] at hd
  have ht := ((flat_iff X (p+1) f (fun _ => 0)).mp hd).2
  have hc : ∀ i, f (i+1) - f i = 0 := by
    intro i
    have hh := congrArg (fun z : X.Col (p+1+1) => (-1:ZMod N)^(p+1+1).natAbs • z) (ht i)
    simpa only [map_zero, zero_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
      one_smul, smul_zero] using hh
  have ha (i) : f i = f 0 := by
    apply sub_eq_zero.mp
    rw [← arc_diff f i]
    simp [arc,hc]
  refine ⟨fun b => u (.inl (0,b)),?_⟩
  rw [product_d] at hy ⊢
  funext c
  rcases c with ⟨i,b⟩|⟨i,b⟩
  · exact (congrFun hy (.inl (0,b))).trans (congrFun (ha i).symm b)
  · rw [D_vertical,hs]
    simp [Spacetime.assemble]
    exact congrFun (map_zero (X.d p)) b

theorem static_dot (u : Spacetime.Col X p M) (y : Spacetime.Col X (p+1) M)
    (w : Spacetime.Col X (p+1) M)
    (hy : (product X M).d p u = y)
    (hs : ∀ i c, y (.inr (i,c)) = 0)
    (hw : ∀ i c, (product X M).boundary p w (.inl (i,c)) = 0) :
    y ⬝ᵥ w = 0 := by
  obtain ⟨a,ha⟩ := horizontal_primitive X p u y hy hs
  rw [← ha,Cellular.stokes]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases c with ⟨i,b⟩|⟨i,b⟩
  · rw [hw,mul_zero]
  · exact zero_mul _

end
end PolymerGas.Activity
