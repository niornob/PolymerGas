import PolymerGas.Pressure.CopyDensity
import PolymerGas.Pressure.TileEquiv

/-! A multiple and its basic torus can be compared through the identical cut system. -/

namespace PolymerGas.Pressure
open Cubical Quantum
open scoped Classical
noncomputable section

variable {N d L l p : ℕ} [NeZero N] [NeZero L]
variable (u : HermitianData (torus (ZMod N) d L) p)
variable [NeZero l] (w : HermitianData (torus (ZMod N) d l) p)

def DataBound (C s : ℝ) : Prop :=
  (∀ a, ‖u.J a‖ ≤ C) ∧ (∀ c, ‖u.K c‖ ≤ C) ∧
  ∀ b, ∑ j, (‖u.g b j‖ + ‖u.f b j‖) ≤ s

theorem multiple_pressure {r : ℕ} (hd : p+1+(r+1) = d) (hl : 2 ≤ l)
    {β C s : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hu : DataBound u C s) (hw : DataBound w C s) (hv : l ∣ L)
    (he : SplitScores (cutData u l) (cutData w l) (tileEquiv d hv (p+1)))
    (M : ℕ) [NeZero M] :
    dist (realDensity w β M) (realDensity u β M) ≤
      2 * (β * siteCost d p C s * (d * (2/(l:ℝ)))) := by
  have ha := cut_pressure u hd hl hb hC hs hu.1 hu.2.1 hu.2.2 M
  have hb' := cut_pressure w hd hl hb hC hs hw.1 hw.2.1 hw.2.2 M
  have hh := replicated_density (cutData u l) (cutData w l) hd hb hv _ he M
  rw [hh,boundary_exact d hv] at ha
  rw [boundary_exact d (dvd_refl l)] at hb'
  rw [two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add hb' ha)

end
end PolymerGas.Pressure
