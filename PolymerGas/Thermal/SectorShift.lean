import PolymerGas.Duality.CodeProjection
import PolymerGas.Quantum.Resolution

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality ZMod AddChar
variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]

theorem wave_ext {A B : Op N I} (h : ∀ j, A *ᵥ wave j = B *ᵥ wave j) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [wave_resolution,mulVec_sum,mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul,mulVec_smul,h]

theorem clock_wave (b j : I → ZMod N) :
    clock b *ᵥ wave j = wave (j-b) := by
  funext i
  rw [clock,mulVec_diagonal,wave,wave,← map_add_eq_mul,dotProduct_sub]
  rw [neg_sub,sub_eq_add_neg]

variable (X : Cellular (ZMod N)) (p : ℕ)

/-- A clock subtracts its exponent from the Fourier label. The inverse
shift subtracts its exponent from the configuration label. -/
def pauliRepair (d e : X.Col (p+1)) := clock d * shift (-e)

theorem electric_repair (d e : X.Col (p+1)) (a : X.Col p) :
    electricOutcome X p a * pauliRepair X p d e =
      pauliRepair X p d e * electricOutcome X p (a + starLabel X p d) := by
  apply wave_ext
  intro j
  have he : starLabel X p (j-d) = a ↔ starLabel X p j = a + starLabel X p d := by
    rw [starLabel,map_sub,smul_sub,sub_eq_iff_eq_add]
    rfl
  simp only [pauliRepair,← mulVec_mulVec,shift_wave,mulVec_smul,clock_wave,
    electric_wave,he]
  split <;> simp only [shift_wave,mulVec_zero,mulVec_smul,clock_wave,smul_zero]

theorem magnetic_repair (d e : X.Col (p+1)) (b : X.Col (p+1+1)) :
    magneticOutcome X p b * pauliRepair X p d e =
      pauliRepair X p d e * magneticOutcome X p (b + X.d (p+1) e) := by
  apply Matrix.ext_of_mulVec_single
  intro u
  have he : X.d (p+1) (u + -e) = b ↔ X.d (p+1) u = b + X.d (p+1) e := by
    rw [← sub_eq_add_neg,map_sub,sub_eq_iff_eq_add]
  simp only [pauliRepair,← mulVec_mulVec,shift_basis,clock_basis,mulVec_smul,
    magnetic_basis,he]
  split <;> simp only [shift_basis,clock_basis,mulVec_zero,smul_zero]

theorem syndrome_repair (d e : X.Col (p+1)) (a : X.Col p) (b : X.Col (p+1+1)) :
    syndrome X p a b * pauliRepair X p d e =
      pauliRepair X p d e * syndrome X p (a + starLabel X p d) (b + X.d (p+1) e) := by
  rw [syndrome,syndrome,Matrix.mul_assoc,magnetic_repair,← Matrix.mul_assoc,electric_repair,
    Matrix.mul_assoc]

end
end PolymerGas.Thermal
