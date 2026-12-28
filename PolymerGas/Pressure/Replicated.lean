import PolymerGas.Pressure.SplitWaves
import PolymerGas.Pressure.Deletion

/-! The two diagonal scores alone determine the replicated trace.
This avoids choosing an ordering of the independent boxes. -/

namespace PolymerGas.Pressure
open Matrix Quantum
open scoped Classical
noncomputable section

variable {N p : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {B : Type} [Fintype B]
variable (u : HermitianData X p) (w : HermitianData Y p)

def scoreZ (x : X.Col (p+1)) := score u.K u.f (X.d (p+1) x) x
def scoreX (j : X.Col (p+1)) := score u.J u.g (X.boundary p j) j

theorem kernel_scores (τ : ℂ) (x y : X.Col (p+1)) :
    transfer X p τ u.J u.K u.g u.f x y =
      Complex.exp (τ * scoreZ u x) *
        ∑ j, Complex.exp (τ * scoreX u j) * waveFactor (y-x) j := by
  rw [transfer_apply,scoreZ,score_exp]
  simp only [scoreX,waveFactor,← mul_assoc]
  rw [vertical_sum]
  rfl

theorem replicated_transfer (e : B × Y.cell (p+1) ≃ X.cell (p+1))
    (hz : ∀ x, scoreZ u x = ∑ b, scoreZ w (splitConfig e N x b))
    (hx : ∀ j, scoreX u j = ∑ b, scoreX w (splitConfig e N j b))
    (β : ℝ) (M : ℕ) [NeZero M] :
    perturbedTrace u β M = perturbedTrace w β M ^ Fintype.card B := by
  apply copies_trace (splitConfig e N)
  intro x y
  rw [kernel_scores,hz,split_wave_sum e (y-x) _ _ hx,Finset.mul_sum,Complex.exp_sum]
  simp_rw [kernel_scores,Finset.prod_mul_distrib]
  rfl

end
end PolymerGas.Pressure
