import PolymerGas.Trace.Spatial
import PolymerGas.Quantum.Twists

/-! Proposition 2.4. The electric and magnetic twists act on every time step. -/

namespace PolymerGas.Trace
open Quantum Spacetime Matrix ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (τ : ℂ)
  (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ)

theorem shift_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Op N ι) (a s t : ι → ZMod N) : (shift a * A) s t = A (s-a) t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s-a)]
  · simp [shift]
  · intro j _ hj
    have hn : s ≠ j + a := fun e => hj (eq_sub_of_add_eq e.symm)
    simp [shift, hn]
  · simp

/-- The order on the X side is shift, electric twist, then propagator.
The shift subtracts from the row and therefore adds to the time difference. -/
theorem background_entry (ν η : X.Col (p+1)) (α : X.Col p) (b : X.Col (p+1+1))
    (s t : X.Col (p+1)) :
    (wilson X p ν * (Um X p τ K b * NormedSpace.exp ((-τ) • Hz X p K h)) *
      (shift (((-1 : ZMod N) ^ (p+1)) • η) *
        (Ue X p τ J α * NormedSpace.exp ((-τ) • Hx X p J g)))) s t =
      ∑ n, slab X p τ J K g h ν η α b s t n := by
  rw [wilson, clock, Um_kernel, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
    shift_mul_apply, Ue_kernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hs (r q u : ZMod N) : q - (r - u) = q + u - r := by abel
  simp only [slab, vertical, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs,
    signed_shift, map_add_eq_mul]
  ring

theorem twisted_entry (α : X.Col p) (b : X.Col (p+1+1)) (s t : X.Col (p+1)) :
    ((Um X p τ K b * NormedSpace.exp ((-τ) • Hz X p K h)) *
      (Ue X p τ J α * NormedSpace.exp ((-τ) • Hx X p J g))) s t =
      ∑ n, slab X p τ J K g h 0 0 α b s t n := by
  simpa only [wilson, clock_zero, smul_zero, shift_zero, one_mul] using
    background_entry X p τ J K g h 0 0 α b s t

variable {X} (Y : Dual X)

/-- Proposition 2.4. The equality extends to arbitrary spatial columns.
In particular it holds for the four cycles of eq:decoratedTr. The magnetic
input to the weights is written in the coordinates of eq:eta-hor-beta-components. -/
theorem background (ν : X.Col (p+1)) (μ : Y.Col (p+1)) (α : X.Col p)
    (ρ : Y.Col (p+1+1)) (β : ℝ) :
    let dt : ℂ := β / (M : ℂ)
    let b := Y.vartheta (p+1+1) ρ
    let Z := NormedSpace.exp ((-dt) • Hz X p K h)
    let F := NormedSpace.exp ((-dt) • Hx X p J g)
    let B := Um X p dt K b
    let A := Ue X p dt J α
    Matrix.trace (wilson X p ν * B * Z * thooft p Y μ * A * F * (B * Z * A * F) ^ (M-1)) =
      ∑ φ : Col X p M, stdAddChar (φ ⬝ᵥ electric X p M ν α) *
        (∏ c, W X p M dt K g c ((D X p M φ + magnetic X p M (Y.vartheta (p+1) μ) b) c)) *
        ∏ u, V X p M dt J h u (φ u) := by
  intro dt b Z F B A
  have he := decorated_sum X p M dt J K g h ν (Y.vartheta (p+1) μ) α b _ _
    (background_entry X p dt J K g h ν (Y.vartheta (p+1) μ) α b)
    (twisted_entry X p dt J K g h α b)
  simpa only [mul_assoc, thooft, contribution, Z, F, B, A] using he

end
end PolymerGas.Trace
