import PolymerGas.Gauge.Extension

/-! The two homological events governing the twist. -/
namespace PolymerGas.Gauge
open Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (y : OpenSet X p) (ξ : X.Col (p+1+1)) (hξ : X.d (p+1+1) ξ = 0)

def pairing : (X.presentation (p+1)).H →ₗ[ZMod N] ZMod N :=
  (X.presentation (p+1)).descend
    { toFun := fun z => z.val ⬝ᵥ ξ
      map_add' := fun a b => add_dotProduct a.val b.val ξ
      map_smul' := fun c a => smul_dotProduct c a.val ξ }
    (fun w => by
      change X.boundary (p+1+1) w ⬝ᵥ ξ = 0
      rw [dotProduct_comm, ← X.stokes, hξ, zero_dotProduct])

omit [NeZero N] in
theorem pairing_proj (v : (X.presentation (p+1)).Cycle) :
    pairing X p ξ hξ ((X.presentation (p+1)).proj v) = v.val ⬝ᵥ ξ := rfl

omit [NeZero N] in
theorem pairing_inclusion (v : LinearMap.ker (openBoundary X p y)) :
    pairing X p ξ hξ (inclusion X p y v) = v.val ⬝ᵥ (fun i => ξ i.val) :=
  extend_dot X p y ξ v.val

include hξ in
theorem restriction_iff :
    solvable X p ξ y ↔ image X p y ≤ LinearMap.ker (pairing X p ξ hξ) := by
  rw [solvable_iff]
  constructor
  · intro h c hc
    obtain ⟨v,rfl⟩ := hc
    rw [LinearMap.mem_ker, pairing_inclusion]
    exact h _ v.property
  · intro h v hv
    let u : LinearMap.ker (openBoundary X p y) := ⟨v,hv⟩
    exact (pairing_inclusion X p y ξ hξ u).symm.trans
      (LinearMap.mem_ker.mp (h (LinearMap.mem_range_self (inclusion X p y) u)))

theorem pairing_zero_iff :
    pairing X p ξ hξ = 0 ↔ ξ ∈ LinearMap.range (X.d (p+1)) := by
  have he (v : X.Col (p+1+1)) (φ : X.Col (p+1)) :
      X.boundary (p+1) v ⬝ᵥ φ = v ⬝ᵥ X.d (p+1) φ := by
    rw [dotProduct_comm, ← X.stokes, dotProduct_comm]
  rw [← Gas.annihilator _ _ he]
  constructor
  · intro h v hv
    have h' := pairing_proj X p ξ hξ ⟨v,hv⟩
    rw [h] at h'
    exact h'.symm
  · intro h
    apply LinearMap.ext
    intro c
    obtain ⟨v,rfl⟩ := (X.presentation (p+1)).proj_surj c
    exact h _ v.property

include hξ in
theorem off_nonzero (h : image X p y = ⊥) : solvable X p ξ y :=
  (restriction_iff X p y ξ hξ).mpr (h ▸ bot_le)

include hξ in
theorem on_surjective (h : image X p y = ⊤) :
    solvable X p ξ y ↔ ξ ∈ LinearMap.range (X.d (p+1)) := by
  rw [restriction_iff X p y ξ hξ, h, top_le_iff, LinearMap.ker_eq_top, pairing_zero_iff]

end
end PolymerGas.Gauge
