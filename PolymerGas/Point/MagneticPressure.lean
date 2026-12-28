import PolymerGas.Point.MirrorTrace
import PolymerGas.Point.PointPressure

/-! The magnetic point-charge endpoint has the electric estimates with exchanged couplings. -/

namespace PolymerGas.Point
open Quantum Cubical Filter
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem eventually_magnetic_nonzero {p : ℕ} (hd : p+1+(0+1) = D) {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (g f : (torus (ZMod N) D L).cell (p+1) → ZMod N → ℂ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    Matrix.trace ((transfer (torus (ZMod N) D L) p (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) ≠ 0 := by
  filter_upwards [eventually_point_nonzero hb ha hB hs₀ h] with L hc
  intro _ M _ J K g f hk hkb hj hg hf hs
  rw [mirror_trace hd J K g f β M]
  exact hc M (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J)
    (mirrorG hd f) (mirrorF hd g) (fun _ => hk _) (fun _ => hkb _) (fun _ => hj _)
    (mirror_g_zero hd f hf) (mirror_f_zero hd g hg)
    (fun b => (mirror_mass hd g f b).trans_le (hs _))

def magneticPressure {L p : ℕ} [NeZero L] (hd : p+1+(0+1) = D) (β : ℝ)
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (g f : (torus (ZMod N) D L).cell (p+1) → ZMod N → ℂ) (M : ℕ) [NeZero M] :=
  pointPressure β (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J) (mirrorG hd f) (mirrorF hd g) M

theorem eventually_magnetic_pressure {p : ℕ} (hd : p+1+(0+1) = D) {β A B U s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (g f : (torus (ZMod N) D L).cell (p+1) → ZMod N → ℂ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a) (_ : ∀ a, J a ≤ U)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    let Z := Matrix.trace ((transfer (torus (ZMod N) D L) p (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M)
    let P := magneticPressure hd β J K g f M
    let C := pointPressureCost N D β A B U s
    (magneticPressure (N := N) hd β J K 0 0 M).im = 0 ∧
    Complex.exp ((L:ℂ)^D * P) = Z ∧ ‖P‖ ≤ C ∧ Real.exp (-(C * (L:ℝ)^D)) ≤ ‖Z‖ := by
  filter_upwards [eventually_point_pressure (U := U) hb ha hB hs₀ h] with L hc
  intro _ M _ J K g f hk hkb hj hju hg hf hs
  rw [mirror_trace hd J K g f β M]
  exact hc M (mirrorJ (N := N) hd K) (mirrorK (N := N) hd J)
    (mirrorG hd f) (mirrorF hd g) (fun _ => hk _) (fun _ => hkb _) (fun _ => hj _) (fun _ => hju _)
    (mirror_g_zero hd f hf) (mirror_f_zero hd g hg)
    (fun b => (mirror_mass hd g f b).trans_le (hs _))

end
end PolymerGas.Point
