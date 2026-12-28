import Mathlib.Analysis.Fourier.ZMod

/-! Symmetric Fourier conventions on a finite cyclic group. -/

namespace PolymerGas.Fourier

open ZMod AddChar
open scoped ZMod

variable (N : ℕ) [NeZero N]

private noncomputable def norm (N : ℕ) : ℂ := (Real.sqrt N)⁻¹

/-- The symmetric, unitary normalization of the discrete Fourier transform on `ZMod N`.
The character in the forward transform has the negative sign. -/
noncomputable def transform (f : ZMod N → ℂ) : ZMod N → ℂ :=
  norm N • (𝓕 f)

/-- Orthogonality of the standard additive characters. -/
theorem character_sum (a : ZMod N) :
    ∑ x : ZMod N, stdAddChar (a * x) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N ha)

/-- Pointwise forward transform formula with the symmetric normalization. -/
theorem transform_apply (f : ZMod N → ℂ) (k : ZMod N) :
    transform N f k = (Real.sqrt N : ℂ)⁻¹ *
      ∑ x : ZMod N, stdAddChar (-(x * k)) * f x := by
  simp [transform, norm, ZMod.dft_apply, smul_eq_mul]

/-- The inverse symmetric transform, with the positive character. -/
noncomputable def inverseTransform (f : ZMod N → ℂ) : ZMod N → ℂ :=
  fun k ↦ norm N * ∑ x : ZMod N, stdAddChar (x * k) * f x

theorem inverseTransform_eq_reflected (f : ZMod N → ℂ) :
    inverseTransform N f = fun k ↦ transform N f (-k) := by
  funext k
  simp [inverseTransform, transform_apply, norm, mul_neg]

/-- The transform squared reflects its argument. -/
theorem transform_sq (f : ZMod N → ℂ) :
    transform N (transform N f) = fun x ↦ f (-x) := by
  simp only [transform, map_smul]
  rw [ZMod.dft_dft]
  ext x
  simp only [Pi.smul_apply, smul_eq_mul]
  have hs : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ * (N : ℂ) = 1 := by
    have hN : 0 < N := NeZero.pos N
    have hroot : Real.sqrt (N : ℝ) ^ 2 = N := by
      simp [Real.sq_sqrt (Nat.cast_nonneg N)]
    have hrootC : (Real.sqrt (N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
      exact_mod_cast hroot
    field_simp
    rw [hrootC]
    norm_num
  have hs' : norm N * norm N * (N : ℂ) = 1 := by
    simpa [norm, mul_assoc] using hs
  calc
    norm N * (norm N * ((N : ℂ) * f (-x))) =
        (norm N * norm N * (N : ℂ)) * f (-x) := by ring
    _ = f (-x) := by rw [hs', one_mul]

/-- Applying the inverse after the forward transform recovers the input. -/
theorem inverse_transform (f : ZMod N → ℂ) :
    inverseTransform N (transform N f) = f := by
  rw [inverseTransform_eq_reflected, transform_sq]
  funext x
  simp

theorem transform_inverse (f : ZMod N → ℂ) :
    transform N (inverseTransform N f) = f := by
  have h : inverseTransform N f = transform N (fun x ↦ f (-x)) := by
    rw [inverseTransform_eq_reflected]
    unfold transform
    rw [ZMod.dft_comp_neg]
    rfl
  rw [h, transform_sq]
  funext x
  simp

theorem inverse_apply (f : ZMod N → ℂ) (k : ZMod N) :
    inverseTransform N f k = (Real.sqrt N : ℂ)⁻¹ *
      ∑ x : ZMod N, stdAddChar (x * k) * f x := by
  simp [inverseTransform, norm]

theorem delta (a : ZMod N) :
    (N : ℂ)⁻¹ * ∑ x : ZMod N, stdAddChar (a * x) = if a = 0 then 1 else 0 := by
  rw [character_sum]
  split <;> simp [NeZero.ne (N : ℂ)]

end PolymerGas.Fourier
