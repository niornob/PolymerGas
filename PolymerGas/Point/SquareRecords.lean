import PolymerGas.Point.SquareTilt
import PolymerGas.Point.Decisions

namespace PolymerGas.Point

theorem square_records (N Δ v k : ℕ) [NeZero N] :
    N * records (ZMod N × ZMod N × ZMod N × ZMod N) (Δ*(v+k)+1) k = squareCount N Δ v k := by
  simp only [records, Fintype.card_prod, ZMod.card]
  have hcard : N * (N * (N * N)) = N ^ 4 := by
    simp only [pow_succ]
    ring
  rw [hcard, ← pow_mul, squareCount, pow_add, pow_one]
  ring

end PolymerGas.Point
