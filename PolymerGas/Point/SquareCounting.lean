import PolymerGas.Point.SquareReconstruct
import PolymerGas.Point.SquareRecords
import PolymerGas.Point.SingleSurvey
import PolymerGas.Point.SquareRoots

/-! One root label and four slots per successful edge query suffice, including when slots coincide. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N Δ L : ℕ} [NeZero L]

theorem square_count_bound [NeZero N] (hd : (squareGraph L).DegreeLE Δ) :
    SquareCountBound N Δ L := by
  intro r v k _ s hs hv hk
  let w := fun x : Profile N 2 L => centerValue x r
  let C := records (FourLabels N) (Δ * (v+k) + 1) k
  rw [← square_records,Finset.card_eq_sum_card_fiberwise (f := w) (t := Finset.univ)
    (fun x _ => Finset.mem_univ (w x))]
  refine (Finset.sum_le_sum (g := fun _ => C) ?_).trans_eq ?_
  · intro a _
    have ht (x) (hx : x ∈ s.filter fun z => w z = a) := hs x (Finset.mem_filter.mp hx).1
    exact single_survey (square_separates ht (fun _ hx _ hy =>
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
      (square_within hd ht (fun x hx => hv x (Finset.mem_filter.mp hx).1)
        (fun x hx => hk x (Finset.mem_filter.mp hx).1))
  · simp [C,FourLabels,ZMod.card]

end
end PolymerGas.Point
