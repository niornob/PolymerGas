import PolymerGas.Point.SquareEquiv

/-! A multiplicative profile weight gives exactly the connected hard-core gas, with no ordering factor. -/

namespace PolymerGas.Point
open Gas Cubical Cluster
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L} {i j : TorusSite 2 L}
variable {S : Finset (SquareLabel N L)} {a : SquareLabel N L}

def SquareMultiplicative (w : Profile N 2 L → ℂ) :=
  ∀ x y, SquareApart x y → w (squareAdd x y) = w x * w y

theorem square_product {w : Profile N 2 L → ℂ} (h0 : w (squareEmpty N L) = 1)
    (hm : SquareMultiplicative w) (hs : SquareSeparated S) :
    w (squareAssemble S) = ∏ a ∈ S, w a.val := by
  induction S using Finset.induction_on with
  | empty => rw [square_assemble_empty,h0,Finset.prod_empty]
  | @insert a S ha ih =>
    obtain ⟨ht,hx⟩ := (square_separated_insert ha).mp hs
    rw [square_assemble_insert ht ha,hm _ _ (square_assemble_apart ht hx),ih ht,Finset.prod_insert ha]

theorem square_product_partition [NeZero N] {w : Profile N 2 L → ℂ}
    (h0 : w (squareEmpty N L) = 1) (hm : SquareMultiplicative w) :
    (∑ x, w x) = partition squareKernel (fun x : SquareLabel N L => w x.val) := by
  rw [← (squareEquiv N L).sum_comp,← square_partition]
  exact Finset.sum_congr rfl fun s _ => square_product h0 hm s.property

end
end PolymerGas.Point
