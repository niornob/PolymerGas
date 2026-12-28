import PolymerGas.Gauge.Twist
import PolymerGas.Gas.Affine

/-! The transpose of the restricted coboundary tests both Wilson
characters and cancellation of a background on the open cells. -/
namespace PolymerGas.Gauge
open Matrix ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

def openBoundary : (OpenCells X p y → ZMod N) →ₗ[ZMod N] X.Col (p+1) :=
  (Matrix.of fun i (c : OpenCells X p y) => X.bd (p+1) i c.val).mulVecLin

omit [NeZero N] in
theorem open_stokes (φ : X.Col (p+1)) (v : OpenCells X p y → ZMod N) :
    restrictD X p y φ ⬝ᵥ v = φ ⬝ᵥ openBoundary X p y v := by
  let A := Matrix.of fun i (c : OpenCells X p y) => X.bd (p+1) i c.val
  change (Aᵀ *ᵥ φ) ⬝ᵥ v = φ ⬝ᵥ (A *ᵥ v)
  rw [mulVec_transpose, dotProduct_mulVec]

theorem solvable_iff (ξ : X.Col (p+1+1)) :
    solvable X p ξ y ↔
      ∀ v, openBoundary X p y v = 0 → v ⬝ᵥ (fun c : OpenCells X p y => ξ c.val) = 0 := by
  have he (v : OpenCells X p y → ZMod N) (φ : X.Col (p+1)) :
      openBoundary X p y v ⬝ᵥ φ = v ⬝ᵥ restrictD X p y φ := by
    rw [dotProduct_comm, ← open_stokes, dotProduct_comm]
  rw [solvable, ← Gas.annihilator _ _ he]
  change (∀ v, _ → v ⬝ᵥ -(fun c : OpenCells X p y => ξ c.val) = 0) ↔ _
  simp only [dotProduct_neg, neg_eq_zero]

theorem conditional_character (z : X.Col (p+1)) :
    (∑ φ : ↥(flat X p y), stdAddChar (φ.val ⬝ᵥ z)) /
      (Nat.card (flat X p y) : ℂ) =
        if z ∈ LinearMap.range (openBoundary X p y) then 1 else 0 := by
  have he : Gas.flatSum (restrictD X p y) z =
      ∑ φ : ↥(flat X p y), stdAddChar (φ.val ⬝ᵥ z) := by
    rw [Gas.flatSum, Gas.restrict_sum]
    let e : {φ // restrictD X p y φ = 0} ≃ ↥(flat X p y) :=
      ⟨fun φ => ⟨φ.val, φ.property⟩, fun φ => ⟨φ.val, φ.property⟩, fun _ => rfl, fun _ => rfl⟩
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [← he]
  split
  · next hz =>
    rw [Gas.flatSum_image _ _ (open_stokes X p y) z hz]
    exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · next hz => rw [Gas.flatSum_zero _ _ (open_stokes X p y) z hz, zero_div]

end
end PolymerGas.Gauge
