import PolymerGas.Point.FacePowers
import PolymerGas.Point.Support

/-! The plaquette expansion has the same one-center sum as the star expansion. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (m : X.Col ((0:ℤ)+1+1))

def faceAt (v : FacePowers X M) (c : X.cell ((0:ℤ)+1+1)) (i : ZMod M) := v i c

def faceHistories (M : ℕ) :
    FacePowers X M ≃ (X.cell ((0:ℤ)+1+1) → ZMod M → ZMod N) where
  toFun := faceAt X
  invFun z i c := z c i
  left_inv _ := rfl
  right_inv _ := rfl

def faceTerm (z : X.cell ((0:ℤ)+1+1) → ZMod M → ZMod N) :=
  if ∀ c, ∑ i, z c i = m c then ∏ c, ‖vertexWeight β (K c) (z c)‖ else 0

omit [NeZero N] in
theorem face_term_nonneg (z : X.cell ((0:ℤ)+1+1) → ZMod M → ZMod N) :
    0 ≤ faceTerm X β K m z := by
  unfold faceTerm
  split <;> positivity

theorem faces_bound (M : ℕ) [NeZero M] {B : ℝ} (hb : 0 ≤ β)
    (hk : ∀ c, 0 ≤ K c) (hB : ∀ c, K c ≤ B) :
    (∑ v : FacePowers X M, faceTerm X β K m (faceAt X v)) ≤ ratio N β B ^ (occupied m).card := by
  rw [show faceAt X (M := M) = ⇑(faceHistories X M) from rfl, Equiv.sum_comp]
  unfold faceTerm
  refine (constrained_product (A := ZMod M → ZMod N) (fun c z => ∑ i, z i = m c)
    (fun c z => ‖vertexWeight β (K c) z‖)).le.trans ?_
  refine prod_cap _ _ _ (fun c => Finset.sum_nonneg fun z _ => ?_) (fun c => ?_)
  · split <;> positivity
  · simpa [occupied,ite_not] using vertex_budget M hb (hk c) (hB c) (m c)

end
end PolymerGas.Point
