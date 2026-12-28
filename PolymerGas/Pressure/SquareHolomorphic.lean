import PolymerGas.Pressure.HistoryContinuity
import PolymerGas.Pressure.ClusterContinuity
import PolymerGas.Pressure.FiniteTrace
import PolymerGas.Pressure.LogLift

/-! The connected square pressure is a continuous logarithm and therefore holomorphic wherever the expansion is uniform. -/

namespace PolymerGas.Pressure
open Quantum Cubical Point Cluster
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]

omit [NeZero N] in
theorem label_cost_floor {γ : ℝ} (hg : 0 ≤ γ) (x : SquareLabel N L) :
    γ ≤ labelCost γ x := by
  obtain ⟨r,hr⟩ := x.property
  have hn : 1 ≤ (footprint x.val).card := Finset.card_pos.mpr ⟨r,hr.1⟩
  rw [square_size] at hn
  exact le_mul_of_one_le_right hg (by exact_mod_cast hn :
    (1:ℝ) ≤ (centers x.val:ℝ) + x.val.links.card)

variable (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (M : ℕ) [NeZero M]

def squareDensity (s : Sources N (Link 2 L)) :=
  squarePressure β J K (shiftSource s) (clockSource s) M

theorem square_continuous {γ : ℝ} (hg : 0 < γ) {U : Set (Sources N (Link 2 L))}
    (he : ∀ s ∈ U, SquareExpansion (squareActivity β J K (shiftSource s) (clockSource s) M) γ) :
    ContinuousOn (squareDensity β J K M) U := by
  have hh := cluster_continuous squareKernel (labelCost γ)
    (fun s : Sources N (Link 2 L) => squareActivity β J K (shiftSource s) (clockSource s) M)
    (fun x => (square_activity_continuous β J K M x).continuousOn)
    hg (label_cost_floor hg.le) (show 0 ≤ (sitesPerCell 2:ℝ) * (L:ℝ)^2 * γ by positivity)
    (U := U) (fun s hs => (he s hs).2.2.2.2.2.2)
  exact (continuousOn_const.add hh).div_const _

theorem square_holomorphic {γ : ℝ} (hg : 0 < γ) {U : Set (Sources N (Link 2 L))}
    (ho : IsOpen U) (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c)
    (he : ∀ s ∈ U, SquareExpansion (squareActivity β J K (shiftSource s) (clockSource s) M) γ) :
    DifferentiableOn ℂ (squareDensity β J K M) U := by
  have hv : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  refine log_lift_on (pow_ne_zero 2 hv) ho
    (finite_trace_entire (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) M)
    (square_continuous β J K M hg he) ?_
  intro s hs
  rw [squareDensity,squarePressure,mul_div_cancel₀ _ (pow_ne_zero 2 hv)]
  exact square_trace_exp β J K _ _ M hb hj hk (he s hs)

end
end PolymerGas.Pressure
