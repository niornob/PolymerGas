import PolymerGas.Thermal.CircleTuple
import PolymerGas.Thermal.MatchKernel

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Cluster
variable {b B a r N D L k q n : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {c : ZMod B} {C : TimeCover b B a}
    (h : (k : ℤ)+1+1+(q+1)+1 = D)

def admissibleTuple (m a : ℕ) [NeZero m] [NeZero a]
    (x : Fin (n+1) → Labels (equalBlocks m a) N D L k q) :=
  (∑ i, Sum.elim siteSize siteSize (x i)) < ((L/8 : ℕ) : ℝ) ∧
    Spans Finset.univ (interactions (equalKernel h m a N L) n x)

theorem admissible_iff {z : Fin (n+1) → Labels (equalBlocks B a) N D L k q}
    {w : Fin (n+1) → Labels (equalBlocks b a) N D L k q}
    (hz : ∀ i, LabelMatch C r c (z i) (w i)) (hr : 2*(r+L+1) < b) :
    admissibleTuple h B a z ↔ admissibleTuple h b a w := by
  have he (i j) : equalKernel h B a N L (z i) (z j) = equalKernel h b a N L (w i) (w j) :=
    (hz i).kernel h (by omega) (by omega) (hz j) hr
  have hs (i) := (hz i).size (by omega)
  unfold admissibleTuple interactions
  simp only [edgeWeight,he,hs]

theorem tuple_lift_exists (C : TimeCover b B a) (hb : 8*L ≤ b)
    (w : CircleTuple h N L b a n) (c : ZMod B) (hc : C.coarse c ∈ footprint (w.val 0)) :
    ∃ z : CircleTuple h N L B a n, ∀ i, LabelMatch C (tupleRadius L) c (z.val i) (w.val i) := by
  have hr := radius_fits (NeZero.pos L) hb
  choose z hz using fun i => lift_label C (c := c) (r := tupleRadius L) (by omega)
    (w.val i) (tuple_at h w hc i)
  exact ⟨⟨z,(admissible_iff h hz hr).mpr w.property⟩,hz⟩

theorem tuple_project_exists (C : TimeCover b B a) (hb : 8*L ≤ b)
    (z : CircleTuple h N L B a n) :
    ∃ w : CircleTuple h N L b a n, ∃ c, ∀ i,
      LabelMatch C (tupleRadius L) c (z.val i) (w.val i) := by
  have hr := radius_fits (NeZero.pos L) hb
  obtain ⟨c,hc⟩ := tuple_local h z
  choose w hw using fun i => project_label C (c := c) (r := tupleRadius L) (by omega)
    (z.val i) (hc i)
  exact ⟨⟨w,(admissible_iff h hw hr).mp z.property⟩,c,hw⟩

end
end PolymerGas.Thermal
