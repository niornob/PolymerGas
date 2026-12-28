import PolymerGas.Geometry.Dual
import PolymerGas.Geometry.Time

/-! Product cochains in positive degree. The index p represents P = p+1. -/

namespace PolymerGas.Spacetime
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (M : ℕ)

abbrev Cell := (ZMod M × X.cell (p+1)) ⊕ (ZMod M × X.cell p)
abbrev Col := Cell X p M → R

/-- Labels on spatial cells and time slabs determine precisely one cochain. -/
def assemble : ((ZMod M → X.Col (p+1)) × (ZMod M → X.Col p)) ≃ Col X p M where
  toFun q := Sum.elim (Function.uncurry q.1) (Function.uncurry q.2)
  invFun φ := (fun i b => φ (.inl (i,b)), fun i a => φ (.inr (i,a)))
  left_inv _ := rfl
  right_inv φ := by funext u; cases u <;> rfl

/-- Product coboundary of eq:D-components. -/
def D (φ : Col X p M) : Col X (p+1) M :=
  let q := (assemble X p M).symm φ
  assemble X (p+1) M
    (fun i => X.d (p+1) (q.1 i),
     fun i => X.d p (q.2 i) + (-1 : R) ^ (p+1).natAbs • (q.1 (i+1) - q.1 i))

theorem D_horizontal (φ : Col X p M) (i : ZMod M) (c : X.cell (p+1+1)) :
    D X p M φ (.inl (i,c)) = X.d (p+1) (fun b => φ (.inl (i,b))) c := rfl

theorem D_vertical (φ : Col X p M) (i : ZMod M) (b : X.cell (p+1)) :
    D X p M φ (.inr (i,b)) = X.d p (fun a => φ (.inr (i,a))) b +
      (-1 : R) ^ (p+1).natAbs * (φ (.inl (i+1,b)) - φ (.inl (i,b))) := rfl

/-- Summing the two signed endpoint incidences also handles a repeated vertex. -/
theorem D_incidence [NeZero M] (φ : Col X p M) (i : ZMod M) (b : X.cell (p+1)) :
    D X p M φ (.inr (i,b)) =
      (∑ a, X.bd p a b * φ (.inr (i,a))) +
        ∑ k, timeEndpointCoeff (p+1).natAbs i k * φ (.inl (k,b)) := by
  rw [D_vertical, Cellular.d_apply]
  simp only [timeEndpointCoeff, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

theorem D_sq (φ : Col X p M) : D X (p+1) M (D X p M φ) = 0 := by
  have hs : (-1 : R) ^ (p+1+1).natAbs = -((-1 : R) ^ (p+1).natAbs) := by
    rcases (show (p+1+1).natAbs = (p+1).natAbs + 1 ∨
      (p+1).natAbs = (p+1+1).natAbs + 1 by omega) with h | h
    · rw [h, pow_succ, mul_neg_one]
    · rw [h, pow_succ, mul_neg_one, neg_neg]
  let q := (assemble X p M).symm φ
  funext u
  rcases u with ⟨i,c⟩ | ⟨i,b⟩
  · exact congrFun (X.d_d (p+1) (q.1 i)) c
  · change (X.d (p+1) (X.d p (q.2 i) + (-1 : R) ^ (p+1).natAbs • (q.1 (i+1) - q.1 i)) +
      (-1 : R) ^ (p+1+1).natAbs • (X.d (p+1) (q.1 (i+1)) - X.d (p+1) (q.1 i))) b = 0
    rw [map_add, X.d_d, zero_add, map_smul, map_sub, hs,
      neg_smul, add_neg_cancel]
    rfl

theorem D_one (φ : Col X p 1) (i : ZMod 1) (b : X.cell (p+1)) :
    D X p 1 φ (.inr (i,b)) = X.d p (fun a => φ (.inr (i,a))) b := by
  rw [D_vertical, Subsingleton.elim (i+1) i, sub_self, mul_zero, add_zero]

end
end PolymerGas.Spacetime
