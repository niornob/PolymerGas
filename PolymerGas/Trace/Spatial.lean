import PolymerGas.Trace.Cut
import PolymerGas.Trace.Decorated

/-! Proposition 2.3. The first transfer step carries the two spatial insertions. -/

namespace PolymerGas.Trace
open Quantum Spacetime Matrix ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (τ : ℂ)
  (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ)

/-- Combine any two kernels with the prescribed local expansions.
This is the common trace calculation for Propositions 2.3 and 2.4. -/
theorem decorated_sum (ν η : X.Col (p+1)) (α : X.Col p) (b : X.Col (p+1+1))
    (U T : Op N (X.cell (p+1)))
    (hu : ∀ s t, U s t = ∑ n, slab X p τ J K g h ν η α b s t n)
    (ht : ∀ s t, T s t = ∑ n, slab X p τ J K g h 0 0 α b s t n) :
    Matrix.trace (U * T ^ (M-1)) =
      ∑ φ, contribution X p M τ J K g h (electric X p M ν α) (magnetic X p M η b) φ := by
  rw [cyclic_cut, ← (assemble X p M).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [contribution_assemble]
  rw [← Fintype.prod_sum (fun i a => slab X p τ J K g h (atCut M ν i) (atCut M η i)
    α b (s i) (s (i+1)) a)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp only [hi, atCut, if_true, hu]
  · simp only [hi, atCut, if_false, ht]

variable {X} (Y : Dual X)

omit [NeZero M] [NeZero N] in
/-- The positive magnetic shift has support only on the first slab. -/
theorem magnetic_initial (μ : Y.Col (p+1)) :
    (∀ i c, magnetic X p M (Y.vartheta (p+1) μ) 0 (.inl (i,c)) = 0) ∧
    (∀ i a, magnetic X p M (Y.vartheta (p+1) μ) 0 (.inr (i,a)) =
      if i = 0 then Y.vartheta (p+1) μ a else 0) := by
  refine ⟨fun _ _ => rfl, fun i a => ?_⟩
  change atCut M (Y.vartheta (p+1) μ) i a = _
  by_cases hi : i = 0 <;> simp [atCut, hi]

/-- Proposition 2.3, retaining the exact order of eq:WTtrotter. -/
theorem spatial (ν : LinearMap.ker (X.boundary p)) (μ : LinearMap.ker (Y.boundary (p+1)))
    (β : ℝ) :
    let dt : ℂ := β / (M : ℂ)
    Matrix.trace (NormedSpace.exp ((-dt) • Hz X p K h) * wilson X p ν.val *
      NormedSpace.exp ((-dt) • Hx X p J g) * thooft p Y μ.val *
      (NormedSpace.exp ((-dt) • Hz X p K h) * NormedSpace.exp ((-dt) • Hx X p J g)) ^ (M-1)) =
    ∑ φ : Col X p M, stdAddChar (φ ⬝ᵥ electric X p M ν.val 0) *
      (∏ c, W X p M dt K g c ((D X p M φ + magnetic X p M (Y.vartheta (p+1) μ.val) 0) c)) *
      ∏ u, V X p M dt J h u (φ u) := by
  intro dt
  exact decorated_sum X p M dt J K g h ν.val (Y.vartheta (p+1) μ.val) 0 0 _ _
    (spatial_entry X p dt J K g h ν.val (Y.vartheta (p+1) μ.val))
    (transfer_slab X p dt J K g h)

end
end PolymerGas.Trace
