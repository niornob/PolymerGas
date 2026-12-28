import PolymerGas.Cubical.FineTime

namespace PolymerGas.Activity

open PolymerGas.Cubical

theorem vertex_or_end {M : ℕ} [NeZero M] (I : Segment M) (i : ZMod M)
    (hi : I.vertex i) : I.edge i ∨ i = I.start + (I.width : ZMod M) := by
  by_cases he : I.edge i
  · exact Or.inl he
  · right
    change (i - I.start).val ≤ I.width at hi
    change ¬ (i - I.start).val < I.width at he
    have hval : (i - I.start).val = I.width := by omega
    calc
      i = I.start + (i - I.start) := by abel
      _ = I.start + (I.width : ZMod M) := by
        rw [← ZMod.natCast_zmod_val (i - I.start), hval]

end PolymerGas.Activity
