import PolymerGas.Thermal.MarkedGrid
import PolymerGas.Activity.RealWeights

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)
    (t : ℂ) (A : X.cell p → ZMod N → ℂ) (B : X.cell (p+1+1) → ZMod N → ℂ)

/-- Horizontal magnetic defects cannot start at the zero x step. -/
theorem insertion_link (b : X.cell (p+1)) (j : ZMod N) :
    (insertion X p K f t A B).link b j = delta j :=
  Activity.static_perp p 0 j

/-- On each history contributing to the insertion the plaquette labels
agree across the cut, even before summing over the star powers. -/
theorem cut_plaquettes (s u : X.Col (p+1)) (a : X.Col p)
    (h : (insertion X p K f t A B).weight s u a ≠ 0) :
    X.d (p+1) s = X.d (p+1) u := by
  let d := (-1 : ZMod N) ^ (p+1)
  have he : X.d p a + d • (u - s) = 0 := by
    funext b
    change X.d p a b + d * (u b - s b) = 0
    by_contra hb
    apply h
    rw [Slice.weight,Finset.prod_eq_zero (s := Finset.univ) (f := fun b =>
      (insertion X p K f t A B).link b (X.d p a b + (-1 : ZMod N) ^ (p+1) * (u b - s b)))
      (Finset.mem_univ b) (by simp only [insertion_link]; exact if_neg hb),mul_zero,mul_zero]
  have hx := congrArg (X.d (p+1)) he
  rw [map_add,X.d_d,zero_add,map_smul,map_zero] at hx
  have hd : d * d = 1 := by unfold d; rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hu := congrArg (fun y => d • y) hx
  simp only [smul_smul,hd,one_smul,smul_zero,map_sub,sub_eq_zero] at hu
  exact hu.symm

end
end PolymerGas.Thermal
