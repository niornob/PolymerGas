import PolymerGas.Activity.Split

/-! Separate finite enumerations may choose different decision procedures. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section



theorem total_congr {I : Type} {u v : Fintype I} {f g : I → ℂ} (h : ∀ i, f i = g i) :
    (∑ i ∈ @Finset.univ I u, f i) = ∑ i ∈ @Finset.univ I v, g i := by
  cases Subsingleton.elim u v
  exact Finset.sum_congr rfl fun i _ => h i

theorem double_congr {I J : Type} {u v : Fintype I} {s t : Fintype J}
    {f g : I → J → ℂ} {c : ℂ} (h : ∀ i j, f i j = c * g i j) :
    (∑ i ∈ @Finset.univ I u, ∑ j ∈ @Finset.univ J s, f i j) =
      c * ∑ i ∈ @Finset.univ I v, ∑ j ∈ @Finset.univ J t, g i j := by
  rw [Finset.mul_sum]
  refine total_congr fun i => ?_
  rw [Finset.mul_sum]
  exact total_congr (h i)

end
end PolymerGas.Activity
