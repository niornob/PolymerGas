import PolymerGas.Gauge.WindingEvent

/-! Winding of individual measured components, without a union bound. -/
namespace PolymerGas.Gauge
open Gas Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (Y : Dual X) (p : ℕ)
    (G : Contact (Y.cell (p+1+1))) (loc : G.LocalRows (Y.bd (p+1+1)))

def hasWinding (b : X.Col (p+1+1)) : Prop :=
  ∃ i, G.piece ((Y.vartheta (p+1+1)).symm b) i ∉ LinearMap.range (Y.boundary (p+1))

omit [NeZero N] in
include loc in
theorem component_winding (φ : X.Col (p+1)) :
    hasWinding Y p G (X.d (p+1) φ) → winding X p (X.d (p+1) φ) := by
  rintro ⟨i,hi⟩
  let b := X.d (p+1) φ
  let x := (Y.vartheta (p+1+1)).symm b
  have hx : Y.vartheta (p+1+1) x = b := LinearEquiv.apply_symm_apply _ _
  have hc : Y.boundary (p+1+1) x = 0 := by
    apply (Y.vartheta _).injective
    rw [← Y.map_boundary, hx, map_zero]
    exact X.d_d _ _
  let c := G.piece x i
  have hz : Y.boundary (p+1+1) c = 0 := Contact.piece_cycle loc ⟨x,hc⟩ i
  refine ⟨Y.vartheta _ c, by rw [Y.map_boundary, hz, map_zero], ?_, ?_⟩
  · intro j hj
    have h : x ((Y.θ _).symm j) = 0 := (congrFun hx j).trans hj
    simp [Y.vartheta_apply, c, Contact.piece, h]
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := (Y.vartheta (p+1)).surjective u
    rw [Y.map_boundary] at hu
    exact hi ⟨v,(Y.vartheta _).injective hu⟩

variable (β k : ℝ)

theorem uniform_defects (X : Cellular (ZMod N)) :
    defectLaw X p (fun _ => k) β = defectLaw X p (fun _ => 1) (β*k) := by
  funext b
  simp only [defectLaw, Z, weight, one_mul, ← Finset.mul_sum, mul_assoc]

def windingProb := event (defectLaw X p (fun _ => k) β) (hasWinding Y p G)

theorem winding_measurement (J : X.cell p → ℝ) :
    (windingProb Y p G β k : ℂ) =
      ∑ b, if hasWinding Y p G b then
        reading β (H X p J (fun _ => k)) (magneticOutcome X p b) else 0 := by
  simp [windingProb, event, magnetic_defects, apply_ite Complex.ofReal]

include loc in
theorem component_bound (ht : 0 ≤ β*k) :
    0 ≤ windingProb Y p G β k ∧ windingProb Y p G β k ≤ 1 - ontoProb (β*k) X p := by
  rw [windingProb, uniform_defects, event_fiber]
  exact ⟨event_nonneg (fun _ => (law_pos _ _ _ _ _).le) _,
    winding_bound _ _ _ ht _ (component_winding Y p G loc)⟩

end
end PolymerGas.Gauge
