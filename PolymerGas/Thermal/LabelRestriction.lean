import PolymerGas.Thermal.Incident
import PolymerGas.Point.GridPair

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality

variable {N p s : ℕ} {X Y : Cellular (ZMod N)}

theorem star_restriction (S : Finset (X.cell p)) (f : X.Col (p+1)) :
    ∃ j : X.Col (p+1), ∀ x : X.Col (p+1), (∀ b ∈ incident X p S, x b = j b) →
      ∀ i ∈ S, starLabel X p x i = X.boundary p f i := by
  let r : ZMod N := (-1)^(p+1)
  have hr : r*r = 1 := by simp [r,← mul_pow]
  refine ⟨r • f,?_⟩
  intro x hx i hi
  change r * X.boundary p x i = _
  rw [boundary_local hx i hi,map_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,hr,one_mul]

theorem dual_label (P : SpatialPair X Y p s) (x : X.Col (p+1)) :
    X.d (p+1) x ∘ P.upper.symm = Y.boundary s (x ∘ P.middle.symm) := by
  funext j
  obtain ⟨b,rfl⟩ := P.upper.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply,Cellular.d_apply,Cellular.boundary_apply]
  apply Fintype.sum_equiv P.middle
  intro a
  rw [Function.comp_apply,Equiv.symm_apply_apply,P.upper_inc]

theorem flux_restriction (P : SpatialPair X Y p s)
    (S : Finset (Y.cell s)) (f : Y.Col (s+1)) :
    ∃ u : X.Col (p+1), ∀ x : X.Col (p+1),
      (∀ b ∈ (incident Y s S).image P.middle.symm, x b = u b) →
      ∀ i ∈ S, (X.d (p+1) x ∘ P.upper.symm) i = Y.boundary s f i := by
  refine ⟨f ∘ P.middle,?_⟩
  intro x hx
  rw [dual_label]
  apply boundary_local
  intro b hb
  rw [Function.comp_apply,hx _ (Finset.mem_image_of_mem _ hb),Function.comp_apply,
    Equiv.apply_symm_apply]

end
end PolymerGas.Thermal
