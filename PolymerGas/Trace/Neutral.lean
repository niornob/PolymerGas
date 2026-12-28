import PolymerGas.Trace.Cyclic
import PolymerGas.Quantum.Kernels
import PolymerGas.Geometry.Spacetime

/-! Proposition 2.2. The finite Trotter trace is an unnormalized sum over
all spacetime cochains, with the original four cell weights. -/

namespace PolymerGas.Trace
open Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (τ : ℂ)
  (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ)

def W : Cell X (p+1) M → ZMod N → ℂ :=
  Sum.elim (fun c => Wpar τ (K c.2)) (fun b => Wperp p τ (g b.2))

def V : Cell X p M → ZMod N → ℂ :=
  Sum.elim (fun b => Vpar τ (h b.2)) (fun a => Vperp τ (J a.2))

/-- The factor on a spacetime cochain is the product over all slices and slabs. -/
theorem weight_assemble (s : ZMod M → X.Col (p+1)) (n : ZMod M → X.Col p) :
    (∏ c, W X p M τ K g c (D X p M (assemble X p M (s,n)) c)) *
    (∏ u, V X p M τ J h u (assemble X p M (s,n) u)) =
    ∏ i : ZMod M, horizontal X p τ K h (s i) *
      vertical X p τ J g (s (i+1) - s i) (n i) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_prod_type, horizontal, vertical, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  congr 1
  exact mul_comm _ _

/-- The sum over all intermediate configurations, before grouping cells. -/
theorem slices :
    Matrix.trace (transfer X p τ J K g h ^ M) =
      ∑ s : ZMod M → X.Col (p+1), ∑ n : ZMod M → X.Col p,
        ∏ i : ZMod M, horizontal X p τ K h (s i) *
          vertical X p τ J g (s (i+1) - s i) (n i) := by
  rw [cyclic_power]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [transfer_apply, Finset.mul_sum]
  exact Fintype.prod_sum (fun i a => horizontal X p τ K h (s i) *
    vertical X p τ J g (s (i+1) - s i) a)

/-- Proposition 2.2, with τ = β/M. No limit and no division by a partition function. -/
theorem neutral (β : ℝ) :
    let dt : ℂ := β / (M : ℂ)
    Matrix.trace ((NormedSpace.exp ((-dt) • Hz X p K h) *
      NormedSpace.exp ((-dt) • Hx X p J g)) ^ M) =
    ∑ φ : Col X p M,
      (∏ c, W X p M dt K g c (D X p M φ c)) * (∏ u, V X p M dt J h u (φ u)) := by
  intro dt
  change Matrix.trace (transfer X p dt J K g h ^ M) = _
  rw [slices, ← (assemble X p M).sum_comp, Fintype.sum_prod_type]
  simp_rw [weight_assemble]

end
end PolymerGas.Trace
