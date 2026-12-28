import PolymerGas.Percolation.Projection
import PolymerGas.Percolation.SignedRank

/-! A signed complementary pairing within a single cellular complex.
The backwards pairing need not be the same permutation. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} {X : Cellular (ZMod N)} {p : ℕ}

structure MiddlePair (X : Cellular (ZMod N)) (p : ℕ) where
  mid : X.cell (p+1+1) ≃ X.cell (p+1+1)
  outer : X.cell (p+1+1+1) ≃ X.cell (p+1)
  a : X.cell (p+1+1) → ZMod N
  b : X.cell (p+1+1+1) → ZMod N
  aa : ∀ i, a i * a i = 1
  bb : ∀ j, b j * b j = 1
  inc : ∀ i j, X.bd (p+1+1) i j = a i * b j * X.bd (p+1) (outer j) (mid i)

namespace MiddlePair
variable (P : MiddlePair X p)

def star : OpenSet X p ≃ OpenSet X p where
  toFun y i := !y (P.mid.symm i)
  invFun y i := !y (P.mid i)
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

theorem star_apply (y : OpenSet X p) (i : X.cell (p+1+1)) :
    P.star y (P.mid i) = !y i := by simp [star]

def selected (y : OpenSet X p) :
    OpenCells X p (fun i => !y i) ≃ OpenCells X p (P.star y) where
  toFun i := ⟨P.mid i.val, by rw [star_apply]; exact i.property⟩
  invFun i := ⟨P.mid.symm i.val, i.property⟩
  left_inv i := Subtype.ext (P.mid.symm_apply_apply _)
  right_inv i := Subtype.ext (P.mid.apply_symm_apply _)

theorem count_star (y : OpenSet X p) :
    openCount X p y + openCount X p (P.star y) = Fintype.card (X.cell (p+1+1)) := by
  unfold openCount
  rw [← Equiv.sum_comp P.mid (fun i => if P.star y i then (1:ℕ) else 0),
    ← Finset.sum_add_distrib]
  have h (i : X.cell (p+1+1)) : (if y i then 1 else 0 : ℕ) +
      (if P.star y (P.mid i) then 1 else 0) = 1 := by
    rw [star_apply]
    cases y i <;> rfl
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

variable [Fact N.Prime]

include P in
theorem full_rank :
    Module.finrank (ZMod N) (LinearMap.range (X.boundary (p+1+1))) =
      Module.finrank (ZMod N) (LinearMap.range (X.boundary (p+1))) :=
  Percolation.rank_signed_transpose (X.bd (p+1+1)) (X.bd (p+1))
    P.mid P.outer P.a P.b P.aa P.bb P.inc

end MiddlePair
end
end PolymerGas.Gauge
