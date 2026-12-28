import PolymerGas.Pressure.PointBall
import PolymerGas.Pressure.MirrorSources
import PolymerGas.Point.MagneticPressure

/-! Holomorphy of the magnetic pressure by composition with the dual arrays. -/

namespace PolymerGas.Pressure
open Point Cubical Filter
open scoped Classical
noncomputable section

variable {N D p : ℕ} [NeZero N]
local notation "X" => torus (ZMod N) D

def magneticDensity {L : ℕ} [NeZero L] (hd : p+1+(0+1) = D) (β : ℝ)
    (J : (X L).cell p → ℝ) (K : (X L).cell (p+1+1) → ℝ) (M : ℕ) [NeZero M]
    (s : Sources N ((X L).cell (p+1))) :=
  magneticPressure hd β J K (shiftSource s) (clockSource s) M

theorem eventually_magnetic_analytic (hd : p+1+(0+1) = D)
    {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : (X L).cell p → ℝ) (K : (X L).cell (p+1+1) → ℝ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a) (_ : ∀ a, J a ≤ U),
    let V := Metric.ball (0 : Sources N ((X L).cell (p+1))) r
    let P := magneticDensity (N := N) hd β J K M
    DifferentiableOn ℂ P V ∧ ∀ t ∈ V, ‖P t‖ ≤ pointPressureCost N D β A B U r := by
  obtain ⟨r,hr,he⟩ := eventually_point_analytic (U := U) hb ha hB hs h
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with L hc
  intro _ M _ J K hk hkb hj hu
  have hp := hc M (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J)
    (fun _ => hk _) (fun _ => hkb _) (fun _ => hj _) (fun _ => hu _)
  have heq : magneticDensity (N := N) hd β J K M =
      pointDensity β (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J) M ∘
        mirrorSources (N := N) (L := L) hd := by
    funext t
    rw [Function.comp_apply,pointDensity,(mirror_read hd t).1,(mirror_read hd t).2]
    rfl
  have hm := mirror_ball (N := N) (L := L) hd (hs.trans_lt hr)
  dsimp only
  rw [heq]
  exact ⟨hp.1.comp (mirror_diff hd).differentiableOn hm,fun t ht => hp.2 _ (hm ht)⟩

end
end PolymerGas.Pressure
