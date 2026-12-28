import PolymerGas.Cubical.ProductSigns
import PolymerGas.Gauge.Components

/-! Changing cellular orientations preserves the gauge law and the ratio. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R d L
local notation "Y" => dualGrid R d L
local notation "e" => removeSigns N d L

theorem signs_d (i : ℤ) (z : (Y).Col i) :
    (X).d i (e i z) = e (i+1) ((Y).d i z) :=
  funext (unsign_d R i z)

theorem signs_range (i : ℤ) (z : (Y).Col (i+1)) :
    e (i+1) z ∈ LinearMap.range ((X).d i) ↔ z ∈ LinearMap.range ((Y).d i) := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨w,rfl⟩ := (e i).surjective u
    rw [signs_d] at h
    exact ⟨w,(e _).injective h⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,signs_d _ w⟩

variable (s : ℕ) (t : ℝ) (z : (dualGrid (ZMod N) d L).Col ((s : ℤ)+1+1))

theorem signs_weight :
    weight (X) s (fun _ => 1) t (e (s+1+1) z) = weight (Y) s (fun _ => 1) t z := by
  have he : Fintype.card ((X).cell (s+1+1)) = Fintype.card ((Y).cell (s+1+1)) :=
    Fintype.card_congr (gridCell R d L (s+1+1))
  rw [uniform_weight, uniform_weight, signs_mass, he]

variable [NeZero N]
theorem signs_shift :
    shiftedZ t (X) s (e (s+1+1) z) = shiftedZ t (Y) s z := by
  unfold shiftedZ
  symm
  apply Fintype.sum_equiv (e (s+1)).toEquiv
  intro φ
  rw [LinearEquiv.coe_toEquiv, signs_d, ← map_add, signs_weight]

theorem signs_partition : Z (X) s (fun _ => 1) t = Z (Y) s (fun _ => 1) t := by
  simpa only [shiftedZ, Z, map_zero, add_zero] using
    (signs_shift s t (0 : (Y).Col (s+1+1)))

theorem signs_ratio : ratio t (X) s (e (s+1+1) z) = ratio t (Y) s z := by
  rw [ratio, ratio, signs_shift, signs_partition]

theorem signs_law (φ : (Y).Col (s+1)) :
    law (X) s (fun _ => 1) t (e (s+1) φ) = law (Y) s (fun _ => 1) t φ := by
  rw [law, law, signs_d, signs_weight, signs_partition]

omit [NeZero N] in
theorem signs_winding (hw : winding (Y) s z) :
    winding (X) s (e (s+1+1) z) := by
  obtain ⟨w,hc,hs,hn⟩ := hw
  refine ⟨e (s+1+1) w, by rw [signs_d, hc, map_zero], ?_, mt (signs_range _ _).mp hn⟩
  intro j hj
  change orientation R j.val.2 * z (gridCell R d L _ j) = 0 at hj
  have hh := congrArg (fun u => orientation R j.val.2 * u) hj
  dsimp only at hh
  rw [← mul_assoc, orientation_square, one_mul, mul_zero] at hh
  change orientation R j.val.2 * w (gridCell R d L _ j) = 0
  rw [hs _ hh, mul_zero]

theorem grid_bound (ht : 0 ≤ t) (E : (Y).Col (s+1+1) → Prop)
    (he : ∀ φ, E ((Y).d (s+1) φ) → winding (Y) s ((Y).d (s+1) φ)) :
    0 ≤ event (defectLaw (Y) s (fun _ => 1) t) E ∧
    event (defectLaw (Y) s (fun _ => 1) t) E ≤ 1 - ontoProb t (X) s := by
  rw [event_fiber]
  refine ⟨event_nonneg (fun _ => (law_pos _ _ _ _ _).le) _, ?_⟩
  let F := fun b => E ((e (s+1+1)).symm b)
  have hf (φ : (X).Col (s+1)) : F ((X).d (s+1) φ) → winding (X) s ((X).d (s+1) φ) := by
    obtain ⟨w,rfl⟩ := (e (s+1)).surjective φ
    rw [signs_d, show F _ = E ((Y).d (s+1) w) from
      congrArg E ((e _).symm_apply_apply _)]
    exact fun h => signs_winding _ _ (he w h)
  refine le_trans (le_of_eq ?_) (winding_bound t (X) s ht F hf)
  unfold event
  apply Fintype.sum_equiv (e (s+1)).toEquiv
  intro φ
  simp only [LinearEquiv.coe_toEquiv, F, signs_d, LinearEquiv.symm_apply_apply, signs_law]

end
end PolymerGas.Gauge
