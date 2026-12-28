import PolymerGas.Point.Products
import PolymerGas.Point.Ratio

/-! One-site totals including the empty edge and the zero star label. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

theorem vertex_budget (M : ℕ) [NeZero M] {β J B : ℝ} (hb : 0 ≤ β) (hJ : 0 ≤ J) (hB : J ≤ B)
    (l : ZMod N) :
    (∑ n : ZMod M → ZMod N, if ∑ i, n i = l then ‖vertexWeight β J n‖ else 0) ≤
      if l = 0 then 1 else ratio N β B := by
  calc
    _ = starNorm M β J l / starBase N β J := by
      rw [starNorm,Finset.sum_div]
      refine Finset.sum_congr (by ext; simp) fun n _ => ?_
      split
      · rw [vertexWeight,norm_div,norm_prod,Complex.norm_real,
          Real.norm_of_nonneg (base_pos hb hJ).le]
      · rw [zero_div]
    _ ≤ _ := by
      rw [star_ratio M hb hJ l]
      split
      · exact le_rfl
      · exact ratio_mono hb hJ hB

theorem edge_budget (M : ℕ) [NeZero M] (β : ℝ) (g f : ZMod N → ℂ) {s : ℝ} (hb : 0 ≤ β)
    (hg : g 0 = 0) (hf : f 0 = 0)
    (hs : ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g j‖ + ‖f j‖) ≤ s)
    (p : Prop) [Decidable p] :
    (∑ z : EdgeHistory N M, if z ≠ emptyHistory (Slots M) N ↔ p then
      ‖edgeWeight β g f z‖ else 0) ≤ if p then Real.exp (β*s) - 1 else 1 := by
  by_cases hp : p
  · simp only [hp,iff_true,if_true,← Finset.sum_filter]
    have he : (Finset.univ.filter fun z : EdgeHistory N M => z ≠ emptyHistory (Slots M) N) =
        Finset.univ.erase (emptyHistory (Slots M) N) := by ext; simp
    rw [he]
    exact active_edge β g f hb hg hf hs
  · simp [hp,edgeWeight,history,emptyHistory,amplitude]

end
end PolymerGas.Point
