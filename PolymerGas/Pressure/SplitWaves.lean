import PolymerGas.Pressure.Copies

/-! Reindex both configurations and Fourier labels by the same partition of qudits. -/

namespace PolymerGas.Pressure
open Matrix Quantum
open scoped Classical
noncomputable section

variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {N : ℕ} [NeZero N]

def splitConfig (e : B × J ≃ I) (N : ℕ) :
    (I → ZMod N) ≃ (B → J → ZMod N) where
  toFun x b j := x (e (b,j))
  invFun y i := y (e.symm i).1 (e.symm i).2
  left_inv x := by funext i; simp
  right_inv y := by funext b j; simp

def waveFactor (x j : I → ZMod N) :=
  (∏ _ : I, (N:ℂ)⁻¹) * ZMod.stdAddChar (x ⬝ᵥ j)

theorem split_wave (e : B × J ≃ I) (x j : I → ZMod N) :
    waveFactor x j = ∏ b, waveFactor (splitConfig e N x b) (splitConfig e N j b) := by
  simp only [waveFactor,character_dot,Finset.prod_mul_distrib]
  congr 1
  · rw [← Fintype.prod_prod_type (f := fun _ : B × J => (N:ℂ)⁻¹)]
    exact (e.prod_comp (fun _ => (N:ℂ)⁻¹)).symm
  · rw [← e.prod_comp (fun i => ZMod.stdAddChar (x i * j i)), Fintype.prod_prod_type]
    rfl

theorem split_wave_sum (e : B × J ≃ I) (x : I → ZMod N)
    (F : (I → ZMod N) → ℂ) (G : (J → ZMod N) → ℂ)
    (h : ∀ j, F j = ∑ b, G (splitConfig e N j b)) (τ : ℂ) :
    (∑ j, Complex.exp (τ * F j) * waveFactor x j) =
      ∏ b, ∑ k, Complex.exp (τ * G k) * waveFactor (splitConfig e N x b) k := by
  apply split_sum (splitConfig e N) _
    (fun b k => Complex.exp (τ * G k) * waveFactor (splitConfig e N x b) k)
  intro j
  rw [h,Finset.mul_sum,Complex.exp_sum,split_wave e,Finset.prod_mul_distrib]

end
end PolymerGas.Pressure
