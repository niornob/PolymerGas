import PolymerGas.Point.SquareEncode
import PolymerGas.Point.SquareIsolation

/-! Separation makes the binary flags additive. Propagation supplies the omitted powers on inactive links. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L}

theorem square_encode_apart (h : SquareApart x y) :
    (spatialGraph 2 L).Apart (squareEncode x) (squareEncode y) :=
  fun i j hi hj hm => h i ((square_encode_ne x i).mp hi) j ((square_encode_ne y j).mp hj) (.inl hm)

theorem square_encode_zero : squareEncode (squareEmpty N L) = 0 := by
  funext i
  rcases i with a | b | c <;> simp [squareEncode,squareEmpty,encode,Prod.ext_iff]

theorem square_encode_add (h : SquareApart x y) (hx : Propagates x) (hy : Propagates y) :
    squareEncode (squareAdd x y) = squareEncode x + squareEncode y := by
  rw [square_add_data]
  funext i
  rcases i with a | b | c
  · simp [squareEncode,encode]
  · by_cases hb : b ∈ x.links
    · have he : b ∉ y.links := fun hh =>
        h _ ((mem_footprint x (.inr (.inl b))).mpr hb) _ ((mem_footprint y (.inr (.inl b))).mpr hh)
          ((squareGraph L).self _)
      simp [squareEncode,encode,hb,he]
      exact hy b he
    · by_cases he : b ∈ y.links
      · simp [squareEncode,encode,hb,he]
        exact hx b hb
      · simp [squareEncode,encode,hb,he]
  · simp [squareEncode,encode]

end
end PolymerGas.Point
