import PolymerGas.Thermal.Circuit
import PolymerGas.Thermal.ProductDensity

namespace PolymerGas.Thermal
open Matrix Quantum
open scoped Classical Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {R : Finset I → Finset I}

theorem idle_pull (T : Op N I) :
    pull (Equiv.prodUnique (I → ZMod N) (I → Unit)).symm 1 T = T := by
  rw [pull,conjTranspose_one,one_mul,mul_one]
  ext x y
  simp [insideLift,kroneckerMap]

/-- The identity circuit with trivial local ancillas prepares every product
density, including on the empty site set. -/
theorem idle_prepared (hr : ∀ S, S ⊆ R S) (P : I → Matrix (ZMod N) (ZMod N) ℂ)
    (hp : ∀ i, Density (P i)) : Prepared R (siteProduct P) := by
  let e := (Equiv.prodUnique (I → ZMod N) (I → Unit)).symm
  refine ⟨siteProduct_density P hp, fun _ => ZMod N, fun _ => Unit,
    inferInstance, inferInstance, inferInstance, inferInstance, e, 1, P,
    ?_,by simp,by simp,hp,?_,?_⟩
  · intro i
    exact ⟨(Equiv.prodUnique (ZMod N) Unit).symm,fun _ => rfl⟩
  · intro S T ht
    refine ⟨S,hr S,?_⟩
    rw [show pull e 1 T = T from idle_pull T]
    exact ht
  · intro T
    rw [show pull e 1 T = T from idle_pull T]

theorem prepared_exists (hr : ∀ S, S ⊆ R S) : ∃ ρ : Op N I, Prepared R ρ :=
  ⟨_,idle_prepared hr _ (fun _ => basis_density (0 : ZMod N))⟩

end
end PolymerGas.Thermal
