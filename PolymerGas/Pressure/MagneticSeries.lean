import PolymerGas.Pressure.PointSeries
import PolymerGas.Pressure.MagneticLimit

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Point Cubical Quantum
open scoped Classical
noncomputable section

variable {N D L p : ℕ} [NeZero N] [NeZero L] (hd : p+1+(0+1) = D)
local notation "X" => torus (ZMod N) D L

def magneticSeries (β : ℝ) (J : (X).cell p → ℝ) (K : (X).cell (p+1+1) → ℝ) (M : ℕ) [NeZero M] :
    LogSeries (Sources N ((X).cell (p+1))) :=
  (pointSeries β (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J) M).pull (mirrorSources hd)

theorem mirror_closed {r : ℝ} (hr : 0 ≤ r) :
    Set.MapsTo (mirrorSources (N := N) (L := L) hd) (closedBall 0 r) (closedBall 0 r) := by
  intro x hx
  rw [mem_closedBall,dist_zero_right,norm_le_iff _ hr] at hx ⊢
  intro b
  rw [(mirror_read hd x).1,(mirror_read hd x).2,mirror_mass]
  exact hx _

omit [NeZero L] in
theorem magnetic_series_eventually {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a) (M : ℕ) [NeZero M],
    AbsoluteLog (magneticSeries (N := N) hd β J K M) (closedBall 0 s) ((L:ℂ)^D)
      (magneticDensity hd β J K M) (gamma (ratio N β B)) (smallCostPerCell N D β A B s * (L:ℝ)^D) := by
  filter_upwards [point_series_eventually hb ha hB hs h] with L hc
  intro _ J K hk hkb hj M _
  have he := hc (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J)
    (fun _ => hk _) (fun _ => hkb _) (fun _ => hj _) M
  have hp : magneticDensity (N := N) hd β J K M =
      pointDensity β (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J) M ∘ mirrorSources hd := by
    funext x
    rw [Function.comp_apply,pointDensity,(mirror_read hd x).1,(mirror_read hd x).2]
    rfl
  rw [hp]
  exact he.pull (mirror_closed hd hs)

end
end PolymerGas.Pressure
