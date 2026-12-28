import PolymerGas.Quantum.Weyl
import PolymerGas.Geometry.Dual

/-! Spatial checks and logical operators. The physical degree P is p+1. -/

namespace PolymerGas.Quantum
open Matrix ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)

abbrev State := X.Col (p+1) → ℂ

def star (a : X.cell p) : Op N (X.cell (p+1)) :=
  shift (((-1 : ZMod N) ^ (p+1)) • X.d p (Pi.single a 1))

def plaquette (c : X.cell (p+1+1)) : Op N (X.cell (p+1)) :=
  clock (X.boundary (p+1) (Pi.single c 1))

omit [NeZero N] in
theorem star_exponent (a : X.cell p) (b : X.cell (p+1)) :
    X.d p (Pi.single a 1) b = X.bd p a b := by
  change (fun i => X.bd p i b) ⬝ᵥ Pi.single a 1 = _
  rw [dotProduct_single_one]

omit [NeZero N] in
theorem plaquette_exponent (c : X.cell (p+1+1)) (b : X.cell (p+1)) :
    X.boundary (p+1) (Pi.single c 1) b = X.bd (p+1) b c := by
  change (fun i => X.bd (p+1) b i) ⬝ᵥ Pi.single c 1 = _
  rw [dotProduct_single_one]

/-- The simultaneous +1 eigenspace of the individual checks. -/
def code : Submodule ℂ (State X p) where
  carrier := {v | (∀ a, star X p a *ᵥ v = v) ∧ (∀ c, plaquette X p c *ᵥ v = v)}
  zero_mem' := ⟨fun _ => mulVec_zero _, fun _ => mulVec_zero _⟩
  add_mem' := by
    rintro u v ⟨ua, uc⟩ ⟨va, vc⟩
    exact ⟨fun a => by rw [mulVec_add, ua, va], fun c => by rw [mulVec_add, uc, vc]⟩
  smul_mem' := by
    rintro r v ⟨ha, hc⟩
    exact ⟨fun a => by rw [mulVec_smul, ha], fun c => by rw [mulVec_smul, hc]⟩

theorem checks_commute (a : X.cell p) (c : X.cell (p+1+1)) :
    star X p a * plaquette X p c = plaquette X p c * star X p a := by
  apply shift_clock_commute
  rw [smul_dotProduct, X.stokes, X.boundary_boundary, dotProduct_zero, smul_zero]

def wilson (ν : X.Col (p+1)) : Op N (X.cell (p+1)) := clock ν

variable {X} (Y : Dual X)

def thooft (μ : Y.Col (p+1)) : Op N (X.cell (p+1)) :=
  shift (((-1 : ZMod N) ^ (p+1)) • Y.vartheta (p+1) μ)

theorem wt_basis (ν : X.Col (p+1)) (μ : Y.Col (p+1)) (s : X.Col (p+1)) :
    wilson X p ν *ᵥ Pi.single s 1 =
      stdAddChar (s ⬝ᵥ ν) • (Pi.single s 1 : State X p) ∧
    thooft p Y μ *ᵥ Pi.single s 1 =
      Pi.single (s + ((-1 : ZMod N) ^ (p+1)) • Y.vartheta (p+1) μ) 1 :=
  ⟨clock_basis ν s, shift_basis _ s⟩

theorem plaquette_basis (c : X.cell (p+1+1)) (s : X.Col (p+1)) :
    plaquette X p c *ᵥ Pi.single s 1 =
      stdAddChar (X.d (p+1) s c) • (Pi.single s 1 : State X p) := by
  rw [plaquette, clock_basis, ← X.stokes, dotProduct_single_one]

private theorem fixed_of_commute {J : Type} [Fintype J] {A U : Matrix J J ℂ} {v : J → ℂ}
    (h : A * U = U * A) (hv : A *ᵥ v = v) : A *ᵥ (U *ᵥ v) = U *ᵥ v := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hv]

theorem wilson_preserves (ν : X.Col (p+1)) (hν : X.boundary p ν = 0)
    {v : State X p} (hv : v ∈ code X p) : wilson X p ν *ᵥ v ∈ code X p := by
  constructor
  · intro a
    refine fixed_of_commute ?_ (hv.1 a)
    apply shift_clock_commute
    rw [smul_dotProduct, X.stokes, hν, dotProduct_zero, smul_zero]
  · intro c
    refine fixed_of_commute ?_ (hv.2 c)
    unfold wilson plaquette
    rw [← clock_add, ← clock_add]
    exact congrArg clock (add_comm _ _)

theorem thooft_preserves (μ : Y.Col (p+1)) (hμ : Y.boundary (p+1) μ = 0)
    {v : State X p} (hv : v ∈ code X p) : thooft p Y μ *ᵥ v ∈ code X p := by
  constructor
  · intro a
    refine fixed_of_commute ?_ (hv.1 a)
    unfold thooft star
    rw [← shift_add, ← shift_add]
    exact congrArg shift (add_comm _ _)
  · intro c
    refine fixed_of_commute ?_ (hv.2 c)
    symm
    apply shift_clock_commute
    rw [smul_dotProduct, ← X.stokes, Y.map_boundary, hμ, map_zero, zero_dotProduct, smul_zero]

/-- Proposition 2.1(iv) holds on the whole space, even before imposing closure. -/
theorem mixed (ν : X.Col (p+1)) (μ : Y.Col (p+1)) :
    thooft p Y μ * wilson X p ν =
      stdAddChar (-((-1 : ZMod N) ^ (p+1) * Y.intersection (p+1) μ ν)) •
        (wilson X p ν * thooft p Y μ) := by
  unfold thooft wilson Dual.intersection
  rw [shift_clock, smul_dotProduct, smul_eq_mul]

end
end PolymerGas.Quantum
