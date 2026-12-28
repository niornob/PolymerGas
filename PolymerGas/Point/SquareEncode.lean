import PolymerGas.Point.SquareReduction

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] (z : Profile N 2 L)

def squareEncode : Field (torus (ZMod N) 2 L) :=
  encode (torus (ZMod N) 2 L) z.vertex z.links z.tile
    ((torus (ZMod N) 2 L).d 0 z.vertex,
      (torus (ZMod N) 2 L).boundary (0+1) z.tile)

theorem square_encode_ne (i : TorusSite 2 L) :
    squareEncode z i ≠ 0 ↔ i ∈ footprint z := by
  rcases i with a | b | c
  · simp [squareEncode, encode, mem_footprint, live, Prod.ext_iff]
  · by_cases hb : b ∈ z.links
    · simp [squareEncode, encode, hb, mem_footprint, live]
    · simp [squareEncode, encode, hb, mem_footprint, live]
  · simp [squareEncode, encode, mem_footprint, live, Prod.ext_iff]

theorem square_encode_powers (hz : Propagates z) :
    powersOf (torus (ZMod N) 2 L) (squareEncode z) =
      ((torus (ZMod N) 2 L).d 0 z.vertex,
        (torus (ZMod N) 2 L).boundary (0+1) z.tile) := by
  exact encode_powers _ _ _ _ _ hz

end
end PolymerGas.Point
