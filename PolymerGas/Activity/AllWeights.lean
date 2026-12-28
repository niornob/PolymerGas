import PolymerGas.Activity.ExtendedGas
import PolymerGas.Activity.Canonical
import PolymerGas.Gas.Activities
import PolymerGas.Trace.Neutral

/-! Equal steps. Transport the activities to the V and W arrays used
in the trace formula, before any restriction to a boundary class. -/

namespace PolymerGas.Activity
open Cubical Quantum Gas Duality Spacetime
open scoped Classical
noncomputable section

variable {N M D L : ℕ} [NeZero M] [NeZero L] [NeZero N]
    {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (t u : ZMod M → ℝ)
    (J : (torus (ZMod N) D L).cell (p+1) → ℝ)
    (K : (torus (ZMod N) D L).cell (p+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell (p+1+1) → ZMod N → ℂ)

def rawElectricZ (x : Spacetime.Col (torus (ZMod N) D L) (p+1) M) :=
  fineWeight (X := torus (ZMod N) D L) (p := p)
    (fun c i => electric (Vpar (t i) (f c))) false u J x

def rawMagneticZ (P : ℕ)
    (y : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M) :=
  fineWeight (X := dualGrid (ZMod N) D L) (p := q)
    (fun c i => magnetic (Wperp (P-1) (u i)
      (g ((matching (dual (ZMod N) D L) D (p+1+1) (q+1+1) (by omega)).symm c))))
    true t (fun a => K ((matching (dual (ZMod N) D L) D (p+1+1+1) (q+1) (by omega)).symm a))
    y

variable {k : ℕ}
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (τ : ℝ)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def rawTraceE (x : Spacetime.Col (torus (ZMod N) D L) ((k:ℤ)+1) M) :=
  weight (fun i => electric (Trace.V (torus (ZMod N) D L) (k+1) M τ (fun a => J a) f i)) x

def rawTraceM (y : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M) :=
  weight (fun i => magnetic (Trace.W (torus (ZMod N) D L) (k+1) M τ (fun a => K a) g i))
    (unpair h y)

theorem rawElectricZ_eq (x : Spacetime.Col (torus (ZMod N) D L) ((k:ℤ)+1) M) :
    rawElectricZ (t := fun _ => τ) (u := fun _ => τ) J f x =
      rawTraceE τ J f x := by
  rw [rawTraceE, weight, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  unfold rawElectricZ fineWeight
  congr 1
  · exact Finset.prod_comm
  · rw [Finset.prod_comm]
    simp only [Trace.V, Sum.elim_inr, vertical_eq, column,
      Bool.false_eq_true, if_false, vert]
    rfl

omit [NeZero N] in
private theorem even_vertical_raw (t a : ℂ) (x : ZMod N) :
    magnetic (Wpar t a) (-x) = magnetic (Wpar t a) x := by
  simp [Gas.magnetic, Wpar, Quantum.delta]

set_option maxHeartbeats 600000 in
theorem rawMagneticZ_eq (y : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M) :
    rawMagneticZ h (fun _ => τ) (fun _ => τ) K g (k+2) y =
      rawTraceM (h := h) τ K g y := by
  let z := unpair h y
  let Y := dual (ZMod N) D L
  let P := (k:ℤ)+1+1
  let C := matching Y D P (q+1+1) (by unfold P; omega)
  let A := matching Y D (P+1) (q+1) (by unfold P; omega)
  have he : aligned Y D M P (q+1) h z = y := LinearEquiv.apply_symm_apply _ _
  rw [rawTraceM, weight, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  unfold rawMagneticZ fineWeight
  rw [mul_comm]
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    symm
    refine Fintype.prod_equiv A _ _ fun a => ?_
    change magnetic (Wpar τ (K a)) (z (.inl (i,a))) =
      magnetic (Wpar τ (K (A.symm (A a)))) (y (.inr (i-1,A a)))
    rw [Equiv.symm_apply_apply, ← he, aligned_vertical]
    split <;> simp only [even_vertical_raw]
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    symm
    refine Fintype.prod_equiv C _ _ fun c => ?_
    change magnetic (Wperp (k+1) τ (g c)) (z (.inr (i,c))) =
      magnetic (Wperp (k+1) τ (g (C.symm (C c)))) (y (.inl (i,C c)))
    rw [Equiv.symm_apply_apply, ← he, aligned_horizontal]

end
end PolymerGas.Activity
