import PolymerGas.Point.MirrorData
import PolymerGas.Point.SmallLabels
import PolymerGas.Pressure.ModeAnalytic

/-! The dual source arrays exchange the two species and reindex their modes by signs. -/

namespace PolymerGas.Pressure
open Point Cubical Quantum Duality
open scoped Classical
noncomputable section

variable {N D L p : ℕ} [NeZero N] [NeZero L] (hd : p+1+(0+1) = D)
local notation "X" => torus (ZMod N) D L

def mirrorSources (hd : p+1+(0+1) = D) (s : Sources N ((X).cell (p+1))) : Sources N (Link D L) :=
  pack (mirrorG hd (clockSource s)) (mirrorF hd (shiftSource s))

omit [NeZero N] in
theorem mirror_read (s : Sources N ((X).cell (p+1))) :
    shiftSource (mirrorSources hd s) = mirrorG hd (clockSource s) ∧
    clockSource (mirrorSources hd s) = mirrorF hd (shiftSource s) :=
  read_pack _ _ (mirror_g_zero hd _ (read_zero Sum.inr s)) (mirror_f_zero hd _ (read_zero Sum.inl s))

theorem mirror_ball {r : ℝ} (hr : 0 < r) :
    Set.MapsTo (mirrorSources (N := N) (L := L) hd) (Metric.ball 0 r) (Metric.ball 0 r) := by
  intro s hs
  rw [Metric.mem_ball,dist_zero_right,norm_lt_iff _ hr] at hs ⊢
  intro b
  rw [(mirror_read hd s).1,(mirror_read hd s).2,mirror_mass]
  exact hs _

theorem mirror_diff : Differentiable ℂ (mirrorSources (N := N) (L := L) hd) := by
  refine differentiable_pi.mpr fun b => ?_
  let e := PiLp.continuousLinearEquiv 1 ℂ (fun _ : Mode N ⊕ Mode N => ℂ)
  have hc : Differentiable ℂ (fun s : Sources N ((X).cell (p+1)) => e (mirrorSources hd s b)) := by
    refine differentiable_pi.mpr ?_
    rintro (j | j)
    · exact source_mode Sum.inr (originalCell hd b) (signIndex 0 N (cellMode N b j.val))
    · exact source_mode Sum.inl (originalCell hd b) (signIndex p N (cellMode N b j.val))
  exact e.symm.toContinuousLinearMap.differentiable.comp hc

end
end PolymerGas.Pressure
