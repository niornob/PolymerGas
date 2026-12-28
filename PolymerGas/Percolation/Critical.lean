import PolymerGas.Percolation.Balance
import PolymerGas.Percolation.TorusPair
import PolymerGas.Cubical.Homology

/-! The ordinary self-dual plaquette measure carries a dimension correction.
No identification of this law with an invariant balanced law is needed. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)

def criticalOdds (N : ℕ) := Real.log (Real.sqrt N)

theorem critical_weight (y : OpenSet X p) :
    oddsWeight (criticalOdds N) X p y =
      (Real.sqrt N) ^ (openCount X p y + 2 * betti X p y) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fact.out : N.Prime).pos
  rw [oddsWeight, criticalOdds, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr hn),
    pow_add, pow_mul, Real.sq_sqrt hn.le]

namespace MiddlePair
variable {X p} (P : MiddlePair X p)

theorem weight_balance (y : OpenSet X p) :
    oddsWeight (criticalOdds N) X p y * Real.sqrt N ^ ambientDim X p =
    oddsWeight (criticalOdds N) X p (P.star y) * Real.sqrt N ^ (2 * imageDim X p y) := by
  rw [critical_weight, critical_weight, ← pow_add, ← pow_add]
  have h := P.balance y
  have he := P.count_star y
  have hc := P.cell_count
  have ha := betti_add_openRank X p y
  have hb := betti_add_openRank X p (P.star y)
  congr 1
  omega

theorem full_mass (y : OpenSet X p) (hy : image X p y = ⊤) :
    oddsLaw (criticalOdds N) X p y =
      Real.sqrt N ^ ambientDim X p * oddsLaw (criticalOdds N) X p (P.star y) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fact.out : N.Prime).pos
  have h := P.weight_balance y
  rw [(imageDim_full X p y).mpr hy, two_mul, pow_add, ← mul_assoc] at h
  have he := mul_right_cancel₀ (pow_pos (Real.sqrt_pos.mpr hn) (ambientDim X p)).ne' h
  rw [oddsLaw, oddsLaw, he, mul_comm _ (Real.sqrt N ^ ambientDim X p), mul_div_assoc]

include P in
theorem full_probability (Q : MiddlePair X p) (hq : Q.star = P.star.symm) :
    event (oddsLaw (criticalOdds N) X p) (fun y => image X p y = ⊤) =
      Real.sqrt N ^ ambientDim X p *
        (1 - event (oddsLaw (criticalOdds N) X p) (fun y => image X p y ≠ ⊥)) := by
  rw [← event_compl (oddsLaw_total (criticalOdds N) X p) (fun y => image X p y ≠ ⊥)]
  unfold event
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv P.star
  intro y
  by_cases hy : image X p y = ⊤
  · have hz := (P.full_iff Q hq y).mp hy
    simp [hy,hz,P.full_mass y hy]
  · have hz := mt (P.full_iff Q hq y).mpr hy
    simp [hy,hz]

end MiddlePair

theorem middle_dimension (N p n : ℕ) [Fact N.Prime] :
    ambientDim (middle N p n) p = (2*(p+2)).choose (p+2) := by
  unfold ambientDim middle
  exact (Cubical.coordinateEquiv N (2*(p+2)) (n+3) (p+1)).finrank_eq.trans
    ((Module.finrank_fintype_fun_eq_card _).trans
      (Cubical.direction_count (2*(p+2)) (p+2) _ (by omega)))

theorem middle_critical (N p n : ℕ) [Fact N.Prime] :
    let X := middle N p n
    let μ := oddsLaw (criticalOdds N) X p
    event μ (fun y => image X p y = ⊤) =
      Real.sqrt N ^ (2*(p+2)).choose (p+2) *
        (1 - event μ (fun y => image X p y ≠ ⊥)) := by
  dsimp only
  rw [← middle_dimension N p n]
  exact (torusPair N (n+3) p).full_probability (torusReturn N (n+3) p)
    (torusPair_inverse N (n+3) p)

end
end PolymerGas.Gauge
