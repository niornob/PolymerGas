import PolymerGas.Geometry.Dual
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! A presentation of homology by fillings mapping to cycles. At a primal
degree p+1 the dual partner has physical degree n-p-2. -/

namespace PolymerGas

noncomputable section

structure Presentation (R : Type) [CommRing R] where
  Fill : Type
  Cycle : Type
  [addF : AddCommGroup Fill]
  [addZ : AddCommGroup Cycle]
  [modF : Module R Fill]
  [modZ : Module R Cycle]
  bd : Fill →ₗ[R] Cycle

attribute [instance] Presentation.addF Presentation.addZ Presentation.modF Presentation.modZ

variable {R : Type} [CommRing R]

namespace Presentation

variable (P : Presentation R)

abbrev B := LinearMap.range P.bd
abbrev H := P.Cycle ⧸ P.B
abbrev proj : P.Cycle →ₗ[R] P.H := P.B.mkQ

theorem proj_zero_iff (z : P.Cycle) : P.proj z = 0 ↔ z ∈ P.B := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Linear choices are separate so that two extensions may use the same fillings. -/
structure Section where
  rep : P.H →ₗ[R] P.Cycle
  right : ∀ h, P.proj (rep h) = h

structure Filling where
  lift : P.B →ₗ[R] P.Fill
  right : ∀ b, P.bd (lift b) = b.val

theorem choices {K : Type} [Field K] (Q : Presentation K) :
    Nonempty Q.Section ∧ Nonempty Q.Filling := by
  obtain ⟨s, hs⟩ := Q.proj.exists_rightInverse_of_surjective Q.B.range_mkQ
  obtain ⟨k, hk⟩ := Q.bd.rangeRestrict.exists_rightInverse_of_surjective
    Q.bd.range_rangeRestrict
  exact ⟨⟨⟨s, fun h => LinearMap.congr_fun hs h⟩⟩,
    ⟨⟨k, fun b => congrArg Subtype.val (LinearMap.congr_fun hk b)⟩⟩⟩

variable {P}

def Section.hom (s : P.Section) : P.Cycle →ₗ[R] P.Cycle :=
  s.rep.comp P.proj

def Section.exactPart (s : P.Section) : P.Cycle →ₗ[R] P.B :=
  (LinearMap.id - s.hom).codRestrict P.B fun z => by
    apply (P.proj_zero_iff _).mp
    change P.proj (z - s.rep (P.proj z)) = 0
    rw [map_sub, s.right, sub_self]

theorem Section.exact_val (s : P.Section) (z : P.Cycle) :
    (s.exactPart z).val = z - s.hom z := rfl

theorem Section.hom_boundary (s : P.Section) (b : P.B) : s.hom b.val = 0 := by
  change s.rep (P.proj b.val) = 0
  rw [(P.proj_zero_iff _).mpr b.property, map_zero]

theorem Section.exact_boundary (s : P.Section) (b : P.B) : s.exactPart b.val = b := by
  apply Subtype.ext
  rw [s.exact_val, s.hom_boundary, sub_zero]

end Presentation

/-- Primal degree p+1. Indexing the three consecutive degrees from p
avoids any identification of different dependent cell types by casting. -/
def Cellular.presentation (X : Cellular R) (p : ℤ) : Presentation R where
  Fill := X.Col (p+1+1)
  Cycle := LinearMap.ker (X.boundary p)
  bd := (X.boundary (p+1)).codRestrict _ (X.boundary_boundary p)

/-- Dual of physical degree n-(p+2). -/
def Dual.presentation {X : Cellular R} (Y : Dual X) (p : ℤ) : Presentation R where
  Fill := Y.Col (p+1)
  Cycle := LinearMap.ker (Y.boundary (p+1+1))
  bd := (Y.boundary (p+1)).codRestrict _ (Y.boundary_boundary (p+1))

end
end PolymerGas
