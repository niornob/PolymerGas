import PolymerGas.Thermal.SheetRate
import PolymerGas.Thermal.RegionCost
import PolymerGas.Thermal.PinLower

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Quantum Filter
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

def WindingLower (c : ℝ) (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))) : Prop :=
  Real.exp (-c*(L:ℝ)^(k+1)) ≤ probability (X) (k+1) (electricWinding k) ρ ∧
  Real.exp (-c*(L:ℝ)^(q+1)) ≤ probability (X) (k+1) (magneticWinding h) ρ

variable (u : HermitianData (torus (ZMod N) D L) (k+1)) {β C s : ℝ}
    (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hJ : ∀ a, ‖u.J a‖ ≤ C) (hK : ∀ c, ‖u.K c‖ ≤ C)
    (hg : ∀ b, ∑ j ∈ Finset.univ.erase 0, (‖u.g b j‖ + ‖u.f b j‖) ≤ s)

include h hb hC hs hJ hK hg in
theorem sheet_probability {j : ℕ} (hj : j = k ∨ j = q)
    (F : Set ((X).Col ((k:ℤ)+1) × (X).Col ((k:ℤ)+1+1+1)))
    (hf : HasLocalPin (event (X) (k+1) F) (pinCost D j * L^(j+1))) (m : ℕ) [NeZero m] :
    Real.exp (-sheetRate N D k q β C s * (L:ℝ)^(j+1)) ≤
      probability (X) (k+1) F (symState (X) (k+1) u.J u.K u.g u.f β m) := by
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  obtain ⟨U,v,hu,hv,_,_,_,he⟩ := hf
  exact (area_lower (N := N) hb hC hs hu hj).trans
    (pin_lower P u hb m U v hv (region_cost u U (by omega) hC hJ hK hg) F he)

variable [Nontrivial (ZMod N)] (hl : 7 ≤ L)

include hb hC hs hJ hK hg hl

theorem winding_lower_mesh (m : ℕ) [NeZero m] :
    WindingLower h (sheetRate N D k q β C s)
      (symState (X) (k+1) u.J u.K u.g u.f β m) := by
  obtain ⟨he,hm⟩ := winding_pins (N := N) h hl
  exact ⟨sheet_probability h u hb hC hs hJ hK hg (Or.inl rfl) _ he m,
    sheet_probability h u hb hC hs hJ hK hg (Or.inr rfl) _ hm m⟩

/-- Fixed-temperature lower bounds need no small activity condition. -/
theorem winding_lower :
    WindingLower h (sheetRate N D k q β C s)
      (gibbsState (X) (k+1) u.J u.K u.g u.f β) := by
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  constructor
  · apply ge_of_tendsto (probability_limit P u hb (electricWinding k))
    filter_upwards [eventually_gt_atTop 0] with m hm
    haveI : NeZero m := ⟨hm.ne'⟩
    exact (winding_lower_mesh h u hb hC hs hJ hK hg hl m).1
  · apply ge_of_tendsto (probability_limit P u hb (magneticWinding h))
    filter_upwards [eventually_gt_atTop 0] with m hm
    haveI : NeZero m := ⟨hm.ne'⟩
    exact (winding_lower_mesh h u hb hC hs hJ hK hg hl m).2

end
end PolymerGas.Thermal
