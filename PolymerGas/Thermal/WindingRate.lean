import PolymerGas.Thermal.WindingUpper
import PolymerGas.Thermal.WindingLower

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Quantum Filter
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

def LogRate (a b r x : ℝ) : Prop := 0 < x ∧ a*r ≤ -Real.log x ∧ -Real.log x ≤ b*r

theorem log_rate {a b r x : ℝ} (hl : Real.exp (-b*r) ≤ x)
    (hu : x ≤ Real.exp (-a*r)) : LogRate a b r x := by
  have hx := (Real.exp_pos _).trans_le hl
  have h₁ := Real.log_le_log hx hu
  have h₂ := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp,neg_mul] at h₁ h₂
  exact ⟨hx,by linarith,by linarith⟩

def WindingRate (a b : ℝ) (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))) : Prop :=
  LogRate a b ((L:ℝ)^(k+1)) (probability (X) (k+1) (electricWinding k) ρ) ∧
  LogRate a b ((L:ℝ)^(q+1)) (probability (X) (k+1) (magneticWinding h) ρ)

theorem winding_rate {a b : ℝ} {ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))}
    (hu : WindingUpper h a ρ) (hl : WindingLower h b ρ) : WindingRate h a b ρ :=
  ⟨log_rate hl.1 hu.1,log_rate hl.2 hu.2⟩

end
end PolymerGas.Thermal
