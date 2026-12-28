import PolymerGas.Gauge.Incidence
import PolymerGas.Cubical.Grid

namespace PolymerGas.Point
open Cubical
open scoped Classical

theorem torus_fan {N D L : ℕ} [NeZero L]
    (b : (torus (ZMod N) D L).cell ((0 : ℤ) + 1)) :
    (Finset.univ.filter fun c =>
      (torus (ZMod N) D L).bd ((0 : ℤ) + 1) b c ≠ 0).card ≤ 2 * (D - 1) := by
  let X := torus (ZMod N) D L
  have hsub :
      (Finset.univ.filter fun c : Cell D L (((0 : ℤ) + 1) + 1) =>
        X.bd ((0 : ℤ) + 1) b c ≠ 0) ⊆ PolymerGas.Gauge.cofaces b := by
    intro c hc
    apply (PolymerGas.Gauge.mem_cofaces b c).2
    exact entry_face (R := ZMod N) ((Finset.mem_filter.mp hc).2)
  have hcard := Finset.card_le_card hsub
  have hbound := PolymerGas.Gauge.cofaces_card b
  have hdim : ((D : ℤ) - ((0 : ℤ) + 1)).toNat = D - 1 := by omega
  simpa [X, hdim] using hcard.trans hbound

end PolymerGas.Point
