import PolymerGas.Thermal.Discard

namespace PolymerGas.Thermal
open Matrix
open scoped Classical ComplexOrder
noncomputable section

open Quantum
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {X A : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Finset I → Finset I}

/-- Every permitted unitary and product input give a preparation by
the usual partial trace, without an independence or density assumption
on the output. -/
theorem unitary_prepared (e : (∀ i, X i) ≃ (I → ZMod N) × (∀ i, A i))
    (he : SiteEncoding e) (U : Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (hr : InRange R e U)
    (P : ∀ i, Matrix (X i) (X i) ℂ) (hp : ∀ i, Density (P i)) :
    Prepared R (discard e (U * siteProduct P * Uᴴ)) := by
  have hρ := siteProduct_density P hp
  refine ⟨discard_density e ⟨hρ.1.mul_mul_conjTranspose_same U,?_⟩,
    X,A,inferInstance,inferInstance,inferInstance,inferInstance,e,U,P,
    he,hu,hv,hp,hr,fun T => pull_trace e U T _⟩
  rw [trace_mul_comm _ Uᴴ,← Matrix.mul_assoc,hu,one_mul,hρ.2]

end
end PolymerGas.Thermal
