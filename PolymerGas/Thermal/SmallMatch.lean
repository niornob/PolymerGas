import PolymerGas.Thermal.RootMatch
import PolymerGas.Thermal.FineMeet
import PolymerGas.Thermal.BoundaryMatch

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {p q : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {G : Grid X D L}

omit [NeZero N] in
theorem small_lift (C : TimeCover b B a) (hr : 2*(r+1) < b)
    (w : Small G (equalBlocks b a) d p)
    (hw : InBand (equalBlocks b a) d r (C.coarse c) w.val) :
    ∃ z : Small G (equalBlocks B a) d p, ChainMatch C d r c z.val w.val := by
  obtain ⟨z,h⟩ := ChainMatch.lift_exists C (by omega) hw
  refine ⟨⟨z,(h.closed hr).mpr w.property.1,h.nonzero.mpr w.property.2.1,
    (h.connected G (by omega)).mpr w.property.2.2.1,?_⟩,h⟩
  rw [h.roots_card G (by omega)]
  exact w.property.2.2.2

omit [NeZero N] in
theorem small_project (C : TimeCover b B a) (hr : 2*(r+1) < b)
    (z : Small G (equalBlocks B a) d p)
    (hz : InBand (equalBlocks B a) d r c z.val) :
    ∃ w : Small G (equalBlocks b a) d p, ChainMatch C d r c z.val w.val := by
  obtain ⟨w,h⟩ := ChainMatch.project_exists C (by omega) hz
  refine ⟨⟨w,(h.closed hr).mp z.property.1,h.nonzero.mp z.property.2.1,
    (h.connected G (by omega)).mp z.property.2.2.1,?_⟩,h⟩
  rw [← h.roots_card G (by omega)]
  exact z.property.2.2.2

omit [NeZero N] in
theorem size_match {z : Small G (equalBlocks B a) d p} {w : Small G (equalBlocks b a) d p}
    (h : ChainMatch C d r c z.val w.val) (hr : 2*r < b) : siteSize z = siteSize w := by
  unfold siteSize supp
  rw [h.roots_card G hr]

end
end PolymerGas.Thermal
