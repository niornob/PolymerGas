import PolymerGas.Point.Unhit
import PolymerGas.Point.Budgets
import PolymerGas.Point.Constrained

/-! Sum each vertex exactly once, including zero labels shared by several active edges. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (σ : X.Col ((0:ℤ)+1+1))

def starTerm (n : X.cell 0 → ZMod M → ZMod N) :=
  if ∀ a, ∑ i, n a i = l a then ∏ a, ‖vertexWeight β (J a) (n a)‖ else 0

def edgeTerm (z : X.cell ((0:ℤ)+1) → EdgeHistory N M) :=
  if ∀ b, z b ≠ emptyHistory (Slots M) N ↔ b ∈ E then ∏ b, ‖edgeWeight β (g b) (f b) (z b)‖ else 0

theorem stars_bound (M : ℕ) [NeZero M] {B : ℝ} (hb : 0 ≤ β)
    (hj : ∀ a, 0 ≤ J a) (hB : ∀ a, J a ≤ B) :
    (∑ n, starTerm (M := M) X β J l n) ≤ ratio N β B ^ (occupied l).card := by
  unfold starTerm
  refine (constrained_product (A := ZMod M → ZMod N) (fun a n => ∑ i, n i = l a)
    (fun a n => ‖vertexWeight β (J a) n‖)).le.trans ?_
  refine prod_cap _ _ _ (fun a => Finset.sum_nonneg fun n _ => ?_) (fun a => ?_)
  · split <;> positivity
  · simpa [occupied,ite_not] using vertex_budget M hb (hj a) (hB a) (l a)

theorem edges_bound (M : ℕ) [NeZero M] {s : ℝ} (hb : 0 ≤ β)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    (∑ z, edgeTerm (M := M) X β g f E z) ≤ (Real.exp (β*s) - 1) ^ E.card := by
  unfold edgeTerm
  refine (constrained_product (fun b z => z ≠ emptyHistory (Slots M) N ↔ b ∈ E)
    (fun b z => ‖edgeWeight β (g b) (f b) z‖)).le.trans ?_
  refine prod_cap _ _ _ (fun b => Finset.sum_nonneg fun z _ => ?_) (fun b => ?_)
  · split <;> positivity
  · exact edge_budget M β (g b) (f b) hb (hg b) (hf b) (hs b) (b ∈ E)

theorem independent_sum (M : ℕ) [NeZero M] :
    (∑ u : ZMod M → Layer X, starTerm X β J l (starAt X u) * edgeTerm X β g f E (edgeAt X u)) =
    (∑ n, starTerm (M := M) X β J l n) * ∑ z, edgeTerm (M := M) X β g f E z := by
  rw [← (histories X M).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by
    change starTerm X β J l ((histories X M) ((histories X M).symm (n,z))).1 *
      edgeTerm X β g f E ((histories X M) ((histories X M).symm (n,z))).2 = _
    rw [Equiv.apply_symm_apply]

end
end PolymerGas.Point
