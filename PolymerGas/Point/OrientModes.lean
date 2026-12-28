import PolymerGas.Duality.Weights

/-! Local reorientation acts by an involution on mode labels, also over a composite coefficient ring. -/

namespace PolymerGas.Point
open Quantum Duality ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (e : ZMod N) (he : e * e = 1)

def unitMode (e : ZMod N) (he : e * e = 1) : ZMod N ≃ ZMod N :=
  Function.Involutive.toPerm (fun j => e * j) (fun j => by
    change e * (e * j) = j
    rw [← mul_assoc,he,one_mul])

omit [NeZero N] in
theorem unit_mode_zero : unitMode e he 0 = 0 := mul_zero e

omit [NeZero N] in
theorem sign_mode_zero (p N : ℕ) : signIndex p N 0 = 0 := mul_zero _

theorem unit_modes (g : ZMod N → ℂ) (j : ZMod N) :
    modes (g ∘ unitMode e he) j = modes g (e*j) := by
  apply Fintype.sum_equiv (unitMode e he)
  intro n
  have hh : unitMode e he n * (e*j) = n*j := by
    change e*n*(e*j) = n*j
    rw [mul_mul_mul_comm,he,one_mul]
  rw [Function.comp_apply,hh]

theorem unit_parallel (τ : ℂ) (g : ZMod N → ℂ) (x : ZMod N) :
    Vpar τ (g ∘ unitMode e he) (e*x) = Vpar τ g x := by
  rw [Vpar,Vpar,unit_modes,← mul_assoc,he,one_mul]

theorem unit_transverse (p : ℕ) (τ : ℂ) (g : ZMod N → ℂ) (x : ZMod N) :
    Wperp p τ (g ∘ unitMode e he) (e*x) = Wperp p τ g x := by
  apply Fintype.sum_equiv (unitMode e he)
  intro j
  have hh : (-1 : ZMod N)^(p+1) * j * (e*x) =
      (-1 : ZMod N)^(p+1) * (e*j) * x := by ring
  rw [unit_modes,hh]
  rfl

end
end PolymerGas.Point
