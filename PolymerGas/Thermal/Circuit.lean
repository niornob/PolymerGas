import PolymerGas.Thermal.Pullback
import PolymerGas.Thermal.SiteProduct
import PolymerGas.Thermal.TestUpper

namespace PolymerGas.Thermal
open Matrix Quantum
open scoped Classical Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {X A : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- A site can package the physical qudit and its own ancillary space
in any local basis labelling. The split cannot permute different sites. -/
def SiteEncoding (e : (∀ i, X i) ≃ (I → ZMod N) × (∀ i, A i)) : Prop :=
  ∀ i, ∃ d : X i ≃ ZMod N × A i, ∀ x, d (x i) = ((e x).1 i,(e x).2 i)

/-- Range is measured by how far a physical observable can spread
when pulled back to the input sites. -/
def InRange (R : Finset I → Finset I)
    (e : (∀ i, X i) ≃ (I → ZMod N) × (∀ i, A i))
    (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∀ (S : Finset I) (T : Op N I), OnSites S T →
    ∃ B ⊆ R S, Supported B (pull e U T)

/-- Single preparation with arbitrary finite local ancillas, mixed product
input and discarding specified by the trace identity for all observables. -/
def Prepared (R : Finset I → Finset I) (ρ : Op N I) : Prop :=
  Density ρ ∧ ∃ (X A : I → Type) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, DecidableEq (X i))
    (_ : ∀ i, Fintype (A i)) (_ : ∀ i, DecidableEq (A i))
    (e : (∀ i, X i) ≃ (I → ZMod N) × (∀ i, A i))
    (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (P : ∀ i, Matrix (X i) (X i) ℂ),
    SiteEncoding e ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, Density (P i)) ∧
    InRange R e U ∧ ∀ T, trace (T * ρ) = trace (pull e U T * siteProduct P)

end
end PolymerGas.Thermal
