import PolymerGas.Cubical.TimeBlocks
import PolymerGas.Cubical.BlockLocal

/-! Pair the horizontal copy at i either with the outgoing slab or
with the incoming slab. Translate the time interval in the second case. -/
namespace PolymerGas.Cubical
noncomputable section

variable {M m : ℕ} [NeZero M] [NeZero m]

def slabIndex (incoming : Bool) (i : ZMod M) : ZMod M :=
  if incoming then i+1 else i

namespace TimeBlocks
variable (T : TimeBlocks M m)

def fine (incoming : Bool) (I : Segment m) : Segment M :=
  { T.expand I with start := if incoming then (T.expand I).start - 1 else (T.expand I).start }

theorem fine_edge (incoming : Bool) (I : Segment m) (i : ZMod M) :
    (T.fine incoming I).edge i ↔ I.edge (T.owner (slabIndex incoming i)) := by
  rw [← T.expand_edge]
  cases incoming
  · rfl
  · change (i - ((T.expand I).start - 1)).val < (T.expand I).width ↔
      (i+1 - (T.expand I).start).val < (T.expand I).width
    rw [show i - ((T.expand I).start - 1) = i+1 - (T.expand I).start by abel]

theorem fine_vertex (incoming : Bool) (I : Segment m) (i : ZMod M) (hi : I.edge (T.owner i)) :
    (T.fine incoming I).vertex i := by
  cases incoming
  · exact ((T.fine false I).endpoints ((T.fine_edge false I i).mpr hi)).1
  · have hs : slabIndex true (i-1) = i := sub_add_cancel _ _
    have he := (T.fine_edge true I (i-1)).mpr (by rwa [hs])
    simpa only [sub_add_cancel] using ((T.fine true I).endpoints he).2

end TimeBlocks
end
end PolymerGas.Cubical
