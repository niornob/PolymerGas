import PolymerGas.Thermal.MatchUnique
import PolymerGas.Thermal.MatchWeight
import PolymerGas.Thermal.DoubleLog

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Cluster
variable {b B a r N D L k q n : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {c : ZMod B} {C : TimeCover b B a}
    (h : (k : ℤ)+1+1+(q+1)+1 = D)

abbrev CircleTuple (N L m a n : ℕ) [NeZero N] [NeZero L] [NeZero m] [NeZero a] :=
  ShortTuple (equalKernel h m a N L) (Sum.elim siteSize siteSize) (L/8) n

theorem LabelMatch.activity (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)
    {z : Labels (equalBlocks B a) N D L k q} {w : Labels (equalBlocks b a) N D L k q}
    (hz : LabelMatch C r c z w) (hr : 2*r < b) :
    equalWeights h u t B a z = equalWeights h u t b a w := by
  rcases z with z|z <;> rcases w with w|w <;> simp only [LabelMatch] at hz <;> try contradiction
  · exact match_electric h u t hz hr
  · exact match_magnetic h u t hz hr

def tupleRadius (L : ℕ) := 6*(L/8) + 6*(L/8)

omit [NeZero b] [NeZero L] in
theorem radius_fits (hl : 0 < L) (hb : 8*L ≤ b) :
    2*(tupleRadius L+L+1) < b := by unfold tupleRadius; omega

theorem tuple_at (w : CircleTuple h N L b a n) {x : ZMod b}
    (hx : x ∈ footprint (w.val 0)) :
    ∀ i, ∀ j ∈ footprint (w.val i), Span (tupleRadius L) x j := by
  obtain ⟨y,hy⟩ := tuple_band h (by omega) (by omega) w
  intro i j hj
  exact (hy 0 x (footprint_subset _ _ _ hx)).symm.trans
    (hy i j (footprint_subset _ _ _ hj))

theorem tuple_local (w : CircleTuple h N L b a n) :
    ∃ x, ∀ i, ∀ j ∈ footprint (w.val i), Span (tupleRadius L) x j := by
  obtain ⟨x,hx⟩ := footprint_nonempty (w.val 0)
  exact ⟨x,tuple_at h w hx⟩

end
end PolymerGas.Thermal
