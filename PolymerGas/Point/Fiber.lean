import PolymerGas.Gas.Affine

/-! The remaining Weyl trace at fixed syndrome, normalized by the number of flat spatial cochains. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix Gas
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℤ) (σ : X.Col (p+1+1))
    (ξ ν : X.Col (p+1)) (l : X.Col p)

def syndromeProjector : Op N (X.cell (p+1)) :=
  diagonal (fun z => if X.d (p+1) z = σ then 1 else 0)

def fiberTrace :=
  Matrix.trace (shift (ξ - X.d p l) * clock ν * syndromeProjector X p σ) /
    (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ)

theorem fiber_sum :
    fiberTrace X p σ ξ ν l =
    if ξ - X.d p l = 0 then Xi (X.d (p+1)) 0 ν σ 0 /
      (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ) else 0 := by
  rw [fiberTrace,syndromeProjector,clock,trace,Xi_fiber]
  simp only [diag_apply, mul_diagonal,shift,of_apply,sub_zero]
  by_cases h : ξ - X.d p l = 0
  · rw [if_pos h]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [h]
  · have hn (z : X.Col (p+1)) : z ≠ z + (ξ - X.d p l) := by
      intro he
      exact h (add_left_cancel ((show z + 0 = z by simp).trans he) |>.symm)
    simp [h,hn]

theorem fiber_vanish (h : ξ - X.d p l ≠ 0 ∨ ν ∉ LinearMap.range (X.boundary (p+1))) :
    fiberTrace X p σ ξ ν l = 0 := by
  rw [fiber_sum]
  split
  · next hx =>
      have hn := h.resolve_left (not_not.mpr hx)
      have hh : (0 : X.Col (p+1)) - ν ∉ LinearMap.range (X.boundary (p+1)) := by
        intro he
        exact hn (by simpa using (LinearMap.range (X.boundary (p+1))).neg_mem he)
      rw [Xi_electric_zero _ _ (X.stokes (p+1)) _ _ _ _ hh,zero_div]
  · rfl

theorem fiber_filling (hσ : σ ∈ LinearMap.range (X.d (p+1))) (hξ : ξ - X.d p l = 0)
    (F : X.Col (p+1+1)) (hF : X.boundary (p+1) F = ν) :
    fiberTrace X p σ ξ ν l = stdAddChar (σ ⬝ᵥ F) := by
  obtain ⟨z,hz⟩ := hσ
  have hn : (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [fiber_sum,if_pos hξ,Xi_affine _ _ _ _ _ z (by rw [sub_zero,hz]),sub_zero,
    flatSum_image _ _ (X.stokes (p+1)) ν ⟨F,hF⟩,mul_div_cancel_right₀ _ hn,
    ← hF,← X.stokes (p+1),hz]

end
end PolymerGas.Point
