import PolymerGas.Geometry.Product
import PolymerGas.Cubical.Arc

/-! Cyclic integration of the flatness equation, including the seam at M = 1. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero M] (X : Cellular (ZMod N)) (p : ℤ)
    (s : ZMod M → X.Col (p+1)) (n : ZMod M → X.Col p)

theorem flat_iff :
    (product X M).d p (assemble X p M (s,n)) = 0 ↔
      (∀ i, X.d (p+1) (s i) = 0) ∧
      ∀ i, X.d p (n i) + (-1 : ZMod N)^(p+1).natAbs • (s (i+1) - s i) = 0 := by
  rw [product_d, D, Equiv.symm_apply_apply]
  constructor
  · intro h
    exact ⟨fun i => funext fun b => congrFun h (.inl (i,b)),
      fun i => funext fun b => congrFun h (.inr (i,b))⟩
  · rintro ⟨h,k⟩
    funext c
    rcases c with ⟨i,b⟩ | ⟨i,b⟩
    · exact congrFun (h i) b
    · exact congrFun (k i) b

theorem slab_closed (h : (product X M).d p (assemble X p M (s,n)) = 0) :
    X.d p (∑ i, n i) = 0 := by
  have he := (flat_iff X p s n).mp h
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => he.2 i)
  have hc : ∑ i, s (i+1) = ∑ i, s i := Equiv.sum_comp (Equiv.addRight 1) s
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hc, sub_self, smul_zero, add_zero] at hsum
  rw [map_sum]
  exact hsum

def evolve (u : X.Col (p+1)) (i : ZMod M) :=
  u - (-1 : ZMod N)^(p+1).natAbs • arc (fun j => X.d p (n j)) i

omit [NeZero M] in
theorem evolve_zero (u : X.Col (p+1)) : evolve X p n u 0 = u := by
  simp [evolve,arc]

theorem evolve_flat (u : X.Col (p+1)) (hu : X.d (p+1) u = 0)
    (hn : X.d p (∑ i, n i) = 0) :
    (product X M).d p (assemble X p M (evolve X p n u,n)) = 0 := by
  rw [flat_iff]
  constructor
  · intro i
    simp only [evolve,map_sub,hu,map_smul,arc,map_sum,X.d_d,Finset.sum_const_zero,smul_zero,
      sub_zero]
  · intro i
    rw [map_sum] at hn
    rw [evolve,evolve,sub_sub_sub_cancel_left, ← smul_sub,smul_smul,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_smul,← neg_sub,arc_step,hn,ite_self,sub_zero,
      add_neg_cancel]

theorem evolve_unique (h : (product X M).d p (assemble X p M (s,n)) = 0) :
    evolve X p n (s 0) = s := by
  have he (i) : X.d p (n i) = -((-1 : ZMod N)^(p+1).natAbs • (s (i+1) - s i)) :=
    eq_neg_of_add_eq_zero_left (((flat_iff X p s n).mp h).2 i)
  funext i
  have ha : arc (fun j => X.d p (n j)) i =
      -((-1 : ZMod N)^(p+1).natAbs • (s i - s 0)) := by
    rw [← arc_diff s i]
    simp only [arc,he,Finset.sum_neg_distrib,Finset.smul_sum]
  rw [evolve,ha,smul_neg,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  abel

end
end PolymerGas.Activity
