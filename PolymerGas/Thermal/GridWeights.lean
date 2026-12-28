import PolymerGas.Activity.AllWeights
import PolymerGas.Thermal.Durations

/-! The two time arrays enter opposite factors on the two grids.
The magnetic vertical factors evaluate the dual chain one slab earlier. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Duality Spacetime

variable {N M D L : ℕ} [NeZero M] [NeZero L] [NeZero N] {q : ℤ}
variable {k : ℕ}
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t u : ZMod M → ℝ)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def steps (i : ZMod M) :=
  ordinary (torus (ZMod N) D L) (k+1) (fun a => J a) (fun a => K a) g f (u i) (t i)

theorem grid_electric (x : Spacetime.Col (torus (ZMod N) D L) ((k:ℤ)+1) M) :
    rawElectricZ t u J f x =
      wtE (gridV (steps t u J K f g)) x := by
  rw [wtE, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  unfold rawElectricZ fineWeight
  congr 1
  · exact Finset.prod_comm
  · rw [Finset.prod_comm]
    simp only [gridV, steps, ordinary, Sum.elim_inr, vertical_eq, column,
      Bool.false_eq_true, if_false, vert]
    rfl

omit [NeZero N] in
private theorem magnetic_neg (t a : ℂ) (x : ZMod N) :
    magnetic (Wpar t a) (-x) = magnetic (Wpar t a) x := by
  simp [Gas.magnetic, Wpar, Quantum.delta]

theorem grid_magnetic (y : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M) :
    rawMagneticZ h t u K g (k+2) y =
      wtM (gridW (steps t u J K f g)) (unpair h y) := by
  let z := unpair h y
  let Y := dual (ZMod N) D L
  let P := (k:ℤ)+1+1
  let C := matching Y D P (q+1+1) (by unfold P; omega)
  let A := matching Y D (P+1) (q+1) (by unfold P; omega)
  have he : aligned Y D M P (q+1) h z = y := LinearEquiv.apply_symm_apply _ _
  rw [wtM, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  unfold rawMagneticZ fineWeight
  rw [mul_comm]
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    symm
    refine Fintype.prod_equiv A _ _ fun a => ?_
    change magnetic (Wpar (t i) (K a)) (z (.inl (i,a))) =
      magnetic (Wpar (t i) (K (A.symm (A a)))) (y (.inr (i-1,A a)))
    rw [Equiv.symm_apply_apply, ← he, aligned_vertical]
    split <;> simp only [magnetic_neg]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    symm
    refine Fintype.prod_equiv C _ _ fun c => ?_
    change magnetic (Wperp (k+1) (u i) (g c)) (z (.inr (i,c))) =
      magnetic (Wperp (k+1) (u i) (g (C.symm (C c)))) (y (.inl (i,C c)))
    rw [Equiv.symm_apply_apply, ← he, aligned_horizontal]

end
end PolymerGas.Thermal
