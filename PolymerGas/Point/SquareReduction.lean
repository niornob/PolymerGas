import PolymerGas.Point.DoubleVacuum
import PolymerGas.Point.SquareProduct

/-! The remaining trace identity reduces to multiplicativity across two separated profiles. -/

namespace PolymerGas.Point
open Gas Quantum Cubical Cluster
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L]

theorem square_add_data (x y : Profile N 2 L) :
    squareAdd x y = ⟨x.vertex + y.vertex, x.links ∪ y.links, x.tile + y.tile⟩ := by
  have he : (Finset.univ.filter fun b =>
      (squareMark x + squareMark y) (.inr (.inl b)) ≠ 0) = x.links ∪ y.links := by
    ext b
    by_cases h : b ∈ x.links <;> by_cases k : b ∈ y.links <;>
      simp [squareMark,h,k,Prod.ext_iff]
  unfold squareAdd squareRead
  rw [he]
  rfl

variable [NeZero N]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem square_vacuum (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c) :
    squareWeight β J K g f M (squareEmpty N L) = 1 :=
  double_vacuum (torus (ZMod N) 2 L) β J K g f M hb hj hk

theorem square_trace_of_multiplicative (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c)
    (hm : SquareMultiplicative (squareWeight β J K g f M)) :
    Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) / doubleFactor (torus (ZMod N) 2 L) β J K =
    partition squareKernel (squareActivity β J K g f M) :=
  (square_trace β J K g f M).trans
    (square_product_partition (square_vacuum β J K g f M hb hj hk) hm)

end
end PolymerGas.Point
