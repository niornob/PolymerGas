import PolymerGas.Pressure.QuantumLimit
import PolymerGas.Point.SquarePressure
import PolymerGas.Point.MagneticPressure
import PolymerGas.Activity.FinitePressure

/-! The finite uniform lower bounds pass to the quantum trace at every admissible source. -/

namespace PolymerGas.Pressure
open Filter Point Activity Cubical
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem eventually_square_quantum {β B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (g f : Link 2 L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    let Z := quantumTrace (torus (ZMod N) 2 L) 0 β (fun a => J a) (fun c => K c) g f
    Real.exp (-(squarePressureCost N β B * (L:ℝ)^2)) ≤ ‖Z‖ ∧ Z ≠ 0 := by
  filter_upwards [eventually_square_pressure hb hB h] with L hp
  intro _ J K g f hj hjb hk hkb hg hf hs
  apply quantum_lower_bound
  filter_upwards [eventually_gt_atTop 0] with M hm
  letI : NeZero M := ⟨hm.ne'⟩
  exact (hp M J K g f hj hjb hk hkb hg hf hs).2.2.2

theorem eventually_point_quantum {β A B U s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (g f : Link D L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c) (_ : ∀ c, K c ≤ U)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    let Z := quantumTrace (torus (ZMod N) D L) 0 β (fun a => J a) (fun c => K c) g f
    Real.exp (-(pointPressureCost N D β A B U s * (L:ℝ)^D)) ≤ ‖Z‖ ∧ Z ≠ 0 := by
  filter_upwards [eventually_point_pressure (U := U) hb ha hB hs₀ h] with L hp
  intro _ J K g f hj hjb hk hu hg hf hs
  apply quantum_lower_bound
  filter_upwards [eventually_gt_atTop 0] with M hm
  letI : NeZero M := ⟨hm.ne'⟩
  exact (hp M J K g f hj hjb hk hu hg hf hs).2.2.2

theorem eventually_magnetic_quantum {p : ℕ} (hd : p+1+(0+1) = D) {β A B U s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (g f : (torus (ZMod N) D L).cell (p+1) → ZMod N → ℂ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a) (_ : ∀ a, J a ≤ U)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    let Z := quantumTrace (torus (ZMod N) D L) p β (fun a => J a) (fun c => K c) g f
    Real.exp (-(pointPressureCost N D β A B U s * (L:ℝ)^D)) ≤ ‖Z‖ ∧ Z ≠ 0 := by
  filter_upwards [eventually_magnetic_pressure (U := U) hd hb ha hB hs₀ h] with L hp
  intro _ J K g f hk hkb hj hu hg hf hs
  apply quantum_lower_bound
  filter_upwards [eventually_gt_atTop 0] with M hm
  letI : NeZero M := ⟨hm.ne'⟩
  exact (hp M J K g f hk hkb hj hu hg hf hs).2.2.2

theorem eventually_extended_quantum {k m : ℕ} [NeZero m] {ε A B β s : ℝ}
    (hr : Extended N D (k+2) ε A β s) (hm : m = ⌊β / duration ε A⌋₊) (hB : A ≤ B) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)
    (_ : ∀ a, A ≤ J a ∧ J a ≤ B) (_ : ∀ c, A ≤ K c ∧ K c ≤ B)
    (_ : ∀ c, f c 0 = 0) (_ : ∀ c, g c 0 = 0)
    (_ : ∀ c, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g c j‖ + ‖f c j‖) ≤ s),
    let Z := quantumTrace (torus (ZMod N) D L) (k+1) β (fun a => J a) (fun c => K c) g f
    Real.exp (-(pressureCost N D k m β B s * (L:ℝ)^D)) ≤ ‖Z‖ ∧ Z ≠ 0 := by
  filter_upwards [extended_pressure hr hm hB] with L hp
  intro _ J K f g hj hk hf hg hs
  apply quantum_lower_bound
  filter_upwards [eventually_ge_atTop m] with M hM
  letI : NeZero M := ⟨(lt_of_lt_of_le (NeZero.pos m) hM).ne'⟩
  exact (hp M J K f g hM hj hk hf hg hs).2.2.2

end
end PolymerGas.Pressure
