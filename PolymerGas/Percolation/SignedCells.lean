import PolymerGas.Percolation.Balance
import PolymerGas.Percolation.Relabel

/-! A signed permutation preserving cellular incidence preserves the ranks of
both the selected columns and the complementary rows. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section
variable {N : ℕ} {X : Cellular (ZMod N)}

structure SignedCells (X : Cellular (ZMod N)) where
  perm : ∀ q, Equiv.Perm (X.cell q)
  sign : ∀ q, X.cell q → ZMod N
  sq : ∀ q i, sign q i * sign q i = 1
  inc : ∀ q i j, X.bd q (perm q i) (perm (q+1) j) =
    sign q i * sign (q+1) j * X.bd q i j

namespace SignedCells
variable (g : SignedCells X) (p : ℕ)
local notation "m" => ((p : ℤ) + 1 + 1)

theorem reverse_inc (q : ℤ) (i : X.cell q) (j : X.cell (q+1)) :
    X.bd q i j = g.sign q i * g.sign (q+1) j * X.bd q (g.perm q i) (g.perm (q+1) j) := by
  rw [g.inc, ← mul_assoc, mul_mul_mul_comm (g.sign q i), g.sq, g.sq, one_mul, one_mul]

def act : Equiv.Perm (OpenSet X p) where
  toFun y i := y ((g.perm m).symm i)
  invFun y i := y (g.perm m i)
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

variable (y : OpenSet X p)

theorem act_apply (i : X.cell m) : g.act p y (g.perm m i) = y i := by simp [act]

def selected : OpenCells X p y ≃ OpenCells X p (g.act p y) where
  toFun i := ⟨g.perm m i.val, by rw [act_apply]; exact i.property⟩
  invFun i := ⟨(g.perm m).symm i.val, i.property⟩
  left_inv i := Subtype.ext ((g.perm m).symm_apply_apply _)
  right_inv i := Subtype.ext ((g.perm m).apply_symm_apply _)

theorem count_act : openCount X p (g.act p y) = openCount X p y := by
  rw [openCount_eq_card, openCount_eq_card]
  exact (Fintype.card_congr (g.selected p y)).symm

variable [Fact N.Prime]

theorem rank_act : openRank X p (g.act p y) = openRank X p y := by
  let A := Matrix.of fun i (j : OpenCells X p y) => X.bd (p+1) i j.val
  let B := Matrix.of fun i (j : OpenCells X p (g.act p y)) => X.bd (p+1) i j.val
  change B.rank = A.rank
  symm
  exact (Percolation.rank_signed_transpose A (Matrix.transpose B) (g.perm (p+1))
    (g.selected p y) (g.sign (p+1)) (fun j => g.sign m j.val)
    (g.sq _) (fun j => g.sq _ j.val) (fun i j => g.reverse_inc _ i j.val)).trans
      (Matrix.rank_transpose B)

theorem closed_act : (closedRows X p (g.act p y)).rank = (closedRows X p y).rank := by
  symm
  exact (Percolation.rank_signed_transpose (closedRows X p y)
    (Matrix.transpose (closedRows X p (g.act p y))) (g.selected p (fun i => !y i))
    (g.perm (m+1)) (fun i => g.sign m i.val) (g.sign (m+1))
    (fun i => g.sq _ i.val) (g.sq _) (fun i j => g.reverse_inc _ i.val j)).trans
      (Matrix.rank_transpose _)

theorem dim_act : imageDim X p (g.act p y) = imageDim X p y := by
  have h (z : OpenSet X p) :
      imageDim X p z + openRank X p z +
        Module.finrank (ZMod N) (LinearMap.range (X.boundary m)) =
        openCount X p z + (closedRows X p z).rank := by
    have he := image_rank_balance X p z
    rw [← range_closedRows] at he
    exact he
  have ha := h (g.act p y)
  rw [rank_act, count_act, closed_act] at ha
  have := h y
  omega

theorem law_act (u : ℝ) : oddsLaw u X p (g.act p y) = oddsLaw u X p y := by
  have h := betti_add_openRank X p (g.act p y)
  rw [rank_act] at h
  have he := Nat.add_right_cancel (h.trans (betti_add_openRank X p y).symm)
  rw [oddsLaw, oddsLaw, oddsWeight, oddsWeight, count_act, he]

theorem influence_act (u : ℝ) (F : ℕ → ℝ) (i : X.cell m) :
    Percolation.siteInfluence (oddsLaw u X p) (fun z => F (imageDim X p z)) (g.perm m i) =
    Percolation.siteInfluence (oddsLaw u X p) (fun z => F (imageDim X p z)) i :=
  Percolation.siteInfluence_relabel _ _ (g.act p) _ _ (fun z => g.act_apply p z i)
    (fun z => g.law_act p z u) (fun z => congrArg F (g.dim_act p z))

end SignedCells
end
end PolymerGas.Gauge
