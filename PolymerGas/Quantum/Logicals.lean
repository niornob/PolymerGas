import PolymerGas.Quantum.Code
import PolymerGas.Quantum.Products
import PolymerGas.Geometry.Homology

/-! Proposition 2.1. Spatial Wilson and 't Hooft operators on a finite code. -/

namespace PolymerGas.Quantum
open Matrix ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shift_word (a : ι → ZMod N) :
    shift a = word (fun i => shift (Pi.single i (1 : ZMod N) : ι → ZMod N)) a :=
  (word_eq shift shift_zero shift_add a).symm

theorem clock_word (b : ι → ZMod N) :
    clock b = word (fun i => clock (Pi.single i (1 : ZMod N) : ι → ZMod N)) b :=
  (word_eq clock clock_zero clock_add b).symm

variable (X : Cellular (ZMod N)) (p : ℕ)

theorem wilson_boundary (C : X.Col (p+1+1)) :
    wilson X p (X.boundary (p+1) C) = word (plaquette X p) C := by
  exact (word_eq (fun z => clock (X.boundary (p+1) z))
    (by simp) (fun a b => by simp only [map_add, clock_add]) C).symm

variable {X} (Y : Dual X)

theorem thooft_boundary (D : Y.Col p) :
    thooft p Y (Y.boundary p D) = word (star X p) (Y.vartheta p D) := by
  rw [thooft, ← Y.map_boundary]
  exact (word_eq (fun z => shift (((-1 : ZMod N) ^ (p+1)) • X.d p z))
    (by simp) (fun a b => by simp only [map_add, smul_add, shift_add]) (Y.vartheta p D)).symm

theorem wilson_fixed (C : X.Col (p+1+1)) {v : State X p} (hv : v ∈ code X p) :
    wilson X p (X.boundary (p+1) C) *ᵥ v = v := by
  rw [wilson_boundary]
  exact word_fixed _ _ _ hv.2

theorem thooft_fixed (D : Y.Col p) {v : State X p} (hv : v ∈ code X p) :
    thooft p Y (Y.boundary p D) *ᵥ v = v := by
  rw [thooft_boundary]
  exact word_fixed _ _ _ hv.1

/-- Dual homology at physical degree d−P. For linking the dual degree
is instead d−P−1, as in Dual.presentation. -/
def dualSpatial : Presentation (ZMod N) where
  Fill := Y.Col p
  Cycle := LinearMap.ker (Y.boundary (p+1))
  bd := (Y.boundary p).codRestrict _ (Y.boundary_boundary p)

omit [NeZero N] in
private theorem homologous (P : Presentation (ZMod N)) (x y : P.Cycle)
    (h : P.proj x = P.proj y) : ∃ t, x = y + P.bd t := by
  obtain ⟨t, ht⟩ := (P.proj_zero_iff (x - y)).mp (by rw [map_sub, h, sub_self])
  exact ⟨t, by rw [ht, add_comm, sub_add_cancel]⟩

theorem wilson_class (ν ν' : LinearMap.ker (X.boundary p))
    (h : (X.presentation p).proj ν = (X.presentation p).proj ν')
    {v : State X p} (hv : v ∈ code X p) :
    wilson X p ν.val *ᵥ v = wilson X p ν'.val *ᵥ v := by
  obtain ⟨C, hC⟩ := homologous _ _ _ h
  have he : ν.val = ν'.val + X.boundary (p+1) C :=
    congrArg (fun z : LinearMap.ker (X.boundary p) => z.val) hC
  rw [he, wilson, clock_add, ← mulVec_mulVec, show clock (X.boundary (p+1) C) *ᵥ v = v from
    wilson_fixed p C hv]
  rfl

theorem thooft_class (μ μ' : LinearMap.ker (Y.boundary (p+1)))
    (h : (dualSpatial p Y).proj μ = (dualSpatial p Y).proj μ')
    {v : State X p} (hv : v ∈ code X p) :
    thooft p Y μ.val *ᵥ v = thooft p Y μ'.val *ᵥ v := by
  obtain ⟨D, hD⟩ := homologous _ _ _ h
  have he : μ.val = μ'.val + Y.boundary p D :=
    congrArg (fun z : LinearMap.ker (Y.boundary (p+1)) => z.val) hD
  have ha : thooft p Y μ.val = thooft p Y μ'.val * thooft p Y (Y.boundary p D) := by
    unfold thooft
    rw [he, map_add, smul_add, shift_add]
  rw [ha, ← mulVec_mulVec, thooft_fixed p Y D hv]

/-- Proposition 2.1. Both homology invariances are for the action on the
code. The two factorizations and the mixed relation are matrix equalities. -/
theorem spatialWT (ν : LinearMap.ker (X.boundary p)) (μ : LinearMap.ker (Y.boundary (p+1))) :
    (∀ v ∈ code X p, wilson X p ν.val *ᵥ v ∈ code X p ∧ thooft p Y μ.val *ᵥ v ∈ code X p) ∧
    ((∀ C, wilson X p (X.boundary (p+1) C) = word (plaquette X p) C ∧
      ∀ v ∈ code X p, wilson X p (X.boundary (p+1) C) *ᵥ v = v) ∧
      ∀ ν' : LinearMap.ker (X.boundary p), (X.presentation p).proj ν = (X.presentation p).proj ν' →
        ∀ v ∈ code X p, wilson X p ν.val *ᵥ v = wilson X p ν'.val *ᵥ v) ∧
    ((∀ D, thooft p Y (Y.boundary p D) = word (star X p) (Y.vartheta p D) ∧
      ∀ v ∈ code X p, thooft p Y (Y.boundary p D) *ᵥ v = v) ∧
      ∀ μ' : LinearMap.ker (Y.boundary (p+1)), (dualSpatial p Y).proj μ = (dualSpatial p Y).proj μ' →
        ∀ v ∈ code X p, thooft p Y μ.val *ᵥ v = thooft p Y μ'.val *ᵥ v) ∧
    thooft p Y μ.val * wilson X p ν.val =
      stdAddChar (-((-1 : ZMod N) ^ (p+1) * Y.intersection (p+1) μ.val ν.val)) •
        (wilson X p ν.val * thooft p Y μ.val) :=
  ⟨fun _ hv => ⟨wilson_preserves p _ ν.property hv, thooft_preserves p Y _ μ.property hv⟩,
   ⟨fun C => ⟨wilson_boundary X p C, fun _ hv => wilson_fixed p C hv⟩,
    fun ν' h _ hv => wilson_class p ν ν' h hv⟩,
   ⟨fun D => ⟨thooft_boundary p Y D, fun _ hv => thooft_fixed p Y D hv⟩,
    fun μ' h _ hv => thooft_class p Y μ μ' h hv⟩,
   mixed p Y _ _⟩

end
end PolymerGas.Quantum
