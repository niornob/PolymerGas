import PolymerGas.Trace.Neutral
import PolymerGas.Geometry.Lifts

/-! Local contributions shared by spatial insertions and general backgrounds. -/

namespace PolymerGas.Trace
open Quantum Spacetime Matrix ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (τ : ℂ)
  (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ)

/-- One step. The Wilson phase reads the row, while the column supplies
the next configuration. The vertical variable n belongs to this slab. -/
def slab (ν η : X.Col (p+1)) (α : X.Col p) (b : X.Col (p+1+1))
    (s t : X.Col (p+1)) (n : X.Col p) : ℂ :=
  stdAddChar (s ⬝ᵥ ν + n ⬝ᵥ α) *
    ((∏ c, Wpar τ (K c) (X.d (p+1) s c + b c)) * ∏ a, Vpar τ (h a) (s a)) *
    ((∏ a, Vperp τ (J a) (n a)) * ∏ u, Wperp p τ (g u)
      (X.d p n u + (-1 : ZMod N) ^ (p+1) * (t u - s u) + η u))

def contribution (q : Col X p M) (r : Col X (p+1) M) (φ : Col X p M) : ℂ :=
  stdAddChar (φ ⬝ᵥ q) * (∏ c, W X p M τ K g c ((D X p M φ + r) c)) *
    ∏ u, V X p M τ J h u (φ u)

private theorem phase_sum (f : ZMod M → ZMod N) :
    stdAddChar (∑ i, f i) = ∏ i, stdAddChar (f i) := by
  simpa [dotProduct] using character_dot (fun _ : ZMod M => (1 : ZMod N)) f

theorem contribution_assemble (ν η : X.Col (p+1)) (α : X.Col p) (b : X.Col (p+1+1))
    (s : ZMod M → X.Col (p+1)) (n : ZMod M → X.Col p) :
    contribution X p M τ J K g h (electric X p M ν α) (magnetic X p M η b)
      (assemble X p M (s,n)) =
    ∏ i, slab X p τ J K g h (atCut M ν i) (atCut M η i) α b (s i) (s (i+1)) (n i) := by
  rw [contribution, electric_pairing, phase_sum, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_prod_type, slab, Finset.prod_mul_distrib]
  conv_lhs => rw [mul_assoc]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [mul_mul_mul_comm]
  congr 1
  exact mul_comm _ _

theorem transfer_slab (s t : X.Col (p+1)) :
    transfer X p τ J K g h s t = ∑ n, slab X p τ J K g h 0 0 0 0 s t n := by
  rw [transfer_apply, Finset.mul_sum]
  simp [slab, horizontal, vertical]

theorem mul_shift_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Op N ι) (a s t : ι → ZMod N) : (A * shift a) s t = A s (t+a) := by
  rw [Matrix.mul_apply]
  simp [shift, mul_ite]

omit [NeZero N] in
theorem signed_shift (d s t u : ZMod N) :
    d + (-1 : ZMod N) ^ (p+1) * (t + (-1 : ZMod N) ^ (p+1) * u - s) =
      d + (-1 : ZMod N) ^ (p+1) * (t - s) + u := by
  have he : (-1 : ZMod N) ^ (p+1) * (-1) ^ (p+1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [add_sub_right_comm, mul_add, ← mul_assoc, he, one_mul, add_assoc]

/-- Entry of the first factor in eq:WTtrotter. This calculation works
for arbitrary labels, before restricting the theorem to cycles. -/
theorem spatial_entry (ν η s t : X.Col (p+1)) :
    (NormedSpace.exp ((-τ) • Hz X p K h) * wilson X p ν *
      NormedSpace.exp ((-τ) • Hx X p J g) *
      shift (((-1 : ZMod N) ^ (p+1)) • η)) s t =
      ∑ n, slab X p τ J K g h ν η 0 0 s t n := by
  rw [mul_shift_apply, Hz_kernel, wilson, clock, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul, Hx_kernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [slab, horizontal, vertical, dotProduct_zero, add_zero, Pi.zero_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, signed_shift]
  rw [mul_comm _ (stdAddChar (s ⬝ᵥ ν))]

end
end PolymerGas.Trace
