import PolymerGas.Thermal.LocalReading
import PolymerGas.Thermal.DressedPhases

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)
local notation "W" => dress (X) (k+1) (sectorRepair (N := N) h t hL)
open ZMod

/-- The eigenvalue on the full product basis depends only on the
coordinates in S. No condition on membership in the good event. -/
def LocalEigen {I : Type} [Fintype I] (S : Finset I)
    (B : (I → ZMod N) → (I → ZMod N) → ℂ) (U : Op N I) : Prop :=
  ∃ f : (I → ZMod N) → ℂ, (∀ x, U *ᵥ B x = f x • B x) ∧
    ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem dressed_shift_local (u : (X).Col (((k+1:ℕ):ℤ)+1)) :
    LocalEigen (readSupport (G) (p := k) t u) wave ((W) (shift u)) := by
  refine ⟨fun j => stdAddChar (-(u ⬝ᵥ primalRepair t hL (starLabel (X) (k+1) j))) *
    stdAddChar (u ⬝ᵥ j),?_,?_⟩
  · intro j
    rw [dressed_shift_wave,shift_wave,smul_smul]
  · intro x y he
    obtain ⟨h₁,h₂⟩ := shift_reading_local t hL u x y he
    exact congrArg₂ (fun z w : ZMod N => stdAddChar (-z) * stdAddChar w) h₂ h₁

theorem dressed_clock_local (v : (X).Col (((k+1:ℕ):ℤ)+1)) :
    LocalEigen ((readSupport (H) (p := q) t (v ∘ (P).middle.symm)).image (P).middle.symm)
      (fun x => Pi.single x 1) ((W) (clock v)) := by
  refine ⟨fun x => stdAddChar (-(dualRepair h t hL ((X).d (((k+1:ℕ):ℤ)+1) x) ⬝ᵥ v)) *
    stdAddChar (x ⬝ᵥ v),?_,?_⟩
  · intro x
    rw [dressed_clock_basis,clock_basis,smul_smul]
  · intro x y he
    obtain ⟨h₁,h₂⟩ := clock_reading_local h t hL v x y
      (fun i hi => he _ (Finset.mem_image_of_mem _ hi))
    exact congrArg₂ (fun z w : ZMod N => stdAddChar (-z) * stdAddChar w) h₂ h₁

end
end PolymerGas.Thermal
