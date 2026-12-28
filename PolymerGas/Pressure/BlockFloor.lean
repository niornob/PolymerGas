import PolymerGas.Activity.Region
import PolymerGas.Activity.Blocks

namespace PolymerGas.Pressure
open Activity
noncomputable section

theorem floor_ready {N D k : ℕ} [NeZero N] {ε A β s : ℝ}
    (h : Extended N D (k+2) ε A β s) :
    0 < ⌊β / duration ε A⌋₊ ∧ 0 < β ∧ 1 < ((D:ℤ)-k-4)+1+1 := by
  have ht := h.duration_pos
  have hb := blocks_pos ht h.cold
  have hβ : 0 < β := ht.trans_le h.cold
  have hrange := h.range
  constructor
  · exact hb
  constructor
  · exact hβ
  · omega

end
end PolymerGas.Pressure
