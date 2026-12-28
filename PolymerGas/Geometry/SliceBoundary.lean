import PolymerGas.Geometry.SignedEntries
import PolymerGas.Geometry.CyclicSum
import PolymerGas.Cubical.Cylinder

/-! Splitting the actual product boundary into spatial boundaries and
the difference of the slabs on the two sides of the time cut. -/
namespace PolymerGas.Spacetime
open Cubical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) {M : ℕ} [NeZero M]

theorem boundary_hor (z : Col X (p+1) M) (i : ZMod M) :
    hor X p ((product X M).boundary p z) i =
      X.boundary (p+1) (hor X (p+1) z i) +
        (-1 : R)^(p+1).natAbs • (vert X (p+1) z (i-1) - vert X (p+1) z i) := by
  funext b
  change ∑ c : Cell X (p+1) M, (product X M).bd p (.inl (i,b)) c * z c = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [bd_hh,bd_hv,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [hor,vert,Cellular.boundary_apply]
  refine Eq.trans ?_ (endpoint_sum (p+1).natAbs i (fun j => z (.inr (j,b))))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem boundary_vert (z : Col X (p+1) M) (i : ZMod M) :
    vert X p ((product X M).boundary p z) i =
      X.boundary p (vert X (p+1) z i) := by
  funext a
  change ∑ c : Cell X (p+1) M, (product X M).bd p (.inr (i,a)) c * z c = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp [bd_vh,bd_vv,ite_mul,Finset.sum_ite_irrel,vert,Cellular.boundary_apply]

def collapse (z : Col X p M) : X.Col (p+1) := ∑ i, hor X p z i

theorem collapse_boundary (z : Col X (p+1) M) :
    collapse X p ((product X M).boundary p z) =
      X.boundary (p+1) (collapse X (p+1) z) := by
  unfold collapse
  simp only [boundary_hor, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_back, smul_zero, add_zero, map_sum]

theorem cycle_hor (z : Col X (p+1) M) (hz : (product X M).boundary p z = 0)
    (i : ZMod M) :
    X.boundary (p+1) (hor X (p+1) z i) =
      (-1 : R)^(p+1).natAbs • (vert X (p+1) z i - vert X (p+1) z (i-1)) := by
  have he := boundary_hor X p z i
  rw [hz,show hor X p (0 : Col X p M) i = 0 from rfl,← neg_sub (vert X (p+1) z i),
    smul_neg,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he.symm

theorem cycle_vert (z : Col X (p+1) M) (hz : (product X M).boundary p z = 0)
    (i : ZMod M) : X.boundary p (vert X (p+1) z i) = 0 := by
  rw [← boundary_vert,hz]; rfl

theorem cycle_collapse (z : Col X (p+1) M) (hz : (product X M).boundary p z = 0) :
    X.boundary (p+1) (collapse X (p+1) z) = 0 := by
  rw [← collapse_boundary,hz]
  exact Finset.sum_eq_zero fun _ _ => rfl

end
end PolymerGas.Spacetime
