import PolymerGas.Point.FixedSmall
import PolymerGas.Point.RosterTrace

/-! The full normalized point-charge trace is exactly the projected small partition function. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def bigCoefficient (s : Finset (TorusField N D L)) := familyValue (localWeight β J K g f M) s

def bigMass (x : TorusField N D L) := ‖localWeight β J K g f M x‖

theorem point_projection (hd : 3 ≤ D) (hl : 16 ≤ L) (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) :
    normalizedPoint β J K g f M = projected pointKernel (smallWeight β J K g f M)
      (bigRoster N D L) (bigCoefficient β J K g f M) outerMultiplier := by
  rw [roster_trace β J K g f M hb hj,roster_split,projected]
  exact Finset.sum_congr rfl fun A hA =>
    fixed_small_sum hd hl (Finset.mem_powerset.mp hA) (localWeight β J K g f M)

theorem big_norm (A : Finset (TorusField N D L)) (hA : A ⊆ bigRoster N D L) :
    ‖bigCoefficient β J K g f M A‖ ≤ ∏ a ∈ A, bigMass β J K g f M a :=
  family_majorant _ (big_subset hA)

theorem outer_norm (A : Finset (TorusField N D L)) (x : SmallLabel N D L) :
    ‖outerMultiplier A x‖ ≤ 1 := by
  rw [outerMultiplier,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun a _ => pair_norm a x.val)

theorem big_empty : bigCoefficient β J K g f M ∅ = 1 := family_empty _

theorem outer_empty (x : SmallLabel N D L) : outerMultiplier ∅ x = 1 := Finset.prod_empty

end
end PolymerGas.Point
