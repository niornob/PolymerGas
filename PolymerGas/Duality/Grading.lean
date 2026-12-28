import PolymerGas.Duality.Pair

/-! Regrade a dual complex by physical dimension. The index used by Dual
counts the complementary primal dimension, also outside the cell range. -/

namespace PolymerGas.Duality
open Matrix
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (d : ℤ)

def matching (i k : ℤ) (h : i = d-k) : X.cell i ≃ Y.cell (d-k) :=
  (Y.θ i).symm.trans (Equiv.cast (congrArg Y.cell h))

private def regradedBd (k : ℤ) : Matrix (Y.cell (d-k)) (Y.cell (d-(k+1))) R :=
  Matrix.of fun a b => Y.bd (d-(k+1)) (cast (congrArg Y.cell
    (show d-k = d-(k+1)+1 by omega)) a) b

private theorem regraded_entry (i k : ℤ) (h : i = d-(k+1)) (a : X.cell i) (b : X.cell (i+1)) :
    regradedBd Y d k (matching Y d (i+1) k (by omega) b)
      (matching Y d i (k+1) h a) = X.bd i a b := by
  subst i
  simp [regradedBd, matching, Y.incidence]

def physical : Cellular R where
  cell k := Y.cell (d-k)
  bd := regradedBd Y d
  square k := by
    let i := d-(k+1+1)
    have h : i = d-(k+1+1) := rfl
    let e := matching Y d i (k+1+1) h
    let f := matching Y d (i+1) (k+1) (by omega)
    let g := matching Y d (i+1+1) k (by omega)
    ext x z
    obtain ⟨b, rfl⟩ := g.surjective x
    obtain ⟨a, rfl⟩ := e.surjective z
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hs := congrFun (congrFun (X.square i) a) b
    rw [Matrix.mul_apply, Matrix.zero_apply] at hs
    refine Eq.trans ?_ hs
    symm
    apply Fintype.sum_equiv f
    intro c
    dsimp only [g, f, e]
    rw [regraded_entry Y d (i+1) k (by omega), regraded_entry Y d i (k+1) h, mul_comm]

theorem physical_entry (i k : ℤ) (h : i = d-(k+1)) (a : X.cell i) (b : X.cell (i+1)) :
    (physical Y d).bd k (matching Y d (i+1) k (by omega) b)
      (matching Y d i (k+1) h a) = X.bd i a b :=
  regraded_entry Y d i k h a b

/-- Every dual in Appendix B supplies the local spatial pairing for Theorem 5.2. -/
def ofDual (p s : ℕ) :
    SpatialPair X (physical Y ((p : ℤ)+1+(s+1))) p s where
  lower := matching Y _ _ _ (by omega)
  middle := matching Y _ _ _ (by omega)
  upper := matching Y _ _ _ (by omega)
  lower_inc a b := (regraded_entry Y ((p : ℤ)+1+(s+1)) p (s+1) (by omega) a b).symm
  upper_inc b c := (regraded_entry Y ((p : ℤ)+1+(s+1)) (p+1) s (by omega) b c).symm

end
end PolymerGas.Duality
