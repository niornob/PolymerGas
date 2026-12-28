import PolymerGas.Geometry.Spacetime

/-! Charges in product coordinates. The magnetic charge is written after
the complementary-degree identification with a primal cochain. -/

namespace PolymerGas.Spacetime
open Matrix
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (M : ℕ)

/-- Place a spatial column at the distinguished time only. -/
def atCut {A : Type} [Zero A] (x : A) (i : ZMod M) : A := if i = 0 then x else 0

/-- Horizontal insertion and the same vertical label on every slab. -/
def electric (ν : X.Col (p+1)) (α : X.Col p) : Col X p M :=
  assemble X p M (atCut M ν, fun _ => α)

/-- Horizontal background on every slice and a shift on slab zero. -/
def magnetic (η : X.Col (p+1)) (b : X.Col (p+1+1)) : Col X (p+1) M :=
  assemble X (p+1) M (fun _ => b, atCut M η)

variable [NeZero M]

theorem electric_pairing (s : ZMod M → X.Col (p+1)) (n : ZMod M → X.Col p)
    (ν : X.Col (p+1)) (α : X.Col p) :
    assemble X p M (s,n) ⬝ᵥ electric X p M ν α =
      ∑ i, (s i ⬝ᵥ atCut M ν i + n i ⬝ᵥ α) := by
  unfold dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_add_distrib]
  rfl

theorem electric_initial (φ : Col X p M) (ν : X.Col (p+1)) :
    φ ⬝ᵥ electric X p M ν 0 = (fun b => φ (.inl (0,b))) ⬝ᵥ ν := by
  obtain ⟨⟨s,n⟩, rfl⟩ := (assemble X p M).surjective φ
  rw [electric_pairing, Finset.sum_eq_single 0]
  · simp [atCut]; rfl
  · intro i _ hi
    simp [atCut, hi]
  · simp

/-- The electric chain is a cycle. Its pairing with any coboundary
vanishes by spatial Stokes and cancellation around the time circle.
Here the output charge is in degree p+2 and its suspension input in p+1. -/
theorem electric_cycle (ν : X.Col (p+1+1)) (α : X.Col (p+1))
    (hν : X.boundary (p+1) ν = 0) (hα : X.boundary p α = 0) (φ : Col X p M) :
    D X p M φ ⬝ᵥ electric X (p+1) M ν α = 0 := by
  let q := (assemble X p M).symm φ
  have hh (i : ZMod M) : X.boundary (p+1) (atCut M ν i) = 0 := by
    by_cases hi : i = 0 <;> simp [atCut, hi, hν]
  have ht : ∑ i : ZMod M, q.1 (i+1) ⬝ᵥ α = ∑ i : ZMod M, q.1 i ⬝ᵥ α :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun i => q.1 i ⬝ᵥ α)
  unfold D
  dsimp only
  rw [electric_pairing]
  simp only [add_dotProduct, smul_dotProduct, sub_dotProduct, X.stokes, hh, hα,
    dotProduct_zero, zero_add, ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [ht, sub_self, smul_zero]

omit [NeZero M] in
theorem magnetic_closed (η : X.Col (p+1)) (b : X.Col (p+1+1))
    (hη : X.d (p+1) η = 0) (hb : X.d (p+1+1) b = 0) :
    D X (p+1) M (magnetic X p M η b) = 0 := by
  funext u
  rcases u with ⟨i,c⟩ | ⟨i,a⟩
  · exact congrFun hb c
  · change X.d (p+1) (atCut M η i) a + _ * (b a - b a) = 0
    by_cases hi : i = 0 <;> simp [atCut, hi, hη]

omit [NeZero M] in
theorem magnetic_cycle (Y : Dual X) (μ : Y.Col (p+1)) (ρ : Y.Col (p+1+1))
    (hμ : Y.boundary (p+1) μ = 0) (hρ : Y.boundary (p+1+1) ρ = 0) :
    D X (p+1) M (magnetic X p M (Y.vartheta (p+1) μ) (Y.vartheta (p+1+1) ρ)) = 0 := by
  apply magnetic_closed
  · rw [Y.map_boundary, hμ, map_zero]
  · rw [Y.map_boundary, hρ, map_zero]

end
end PolymerGas.Spacetime
