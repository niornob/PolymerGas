import PolymerGas.Thermal.PauliPhase
import PolymerGas.Quantum.Logicals

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (p : ℕ) (Y : Dual X)

theorem clock_sector (ν : X.Col (p+1)) (hν : X.boundary p ν = 0)
    (a : X.Col p) (b : X.Col (p+1+1)) :
    Commute (clock ν) (syndrome X p a b) := by
  have he := syndrome_repair X p ν 0 a b
  simp only [pauliRepair,neg_zero,shift_zero,mul_one,starLabel,hν,smul_zero,
    add_zero,map_zero] at he
  exact he.symm

theorem shift_sector (u : X.Col (p+1)) (hu : X.d (p+1) u = 0)
    (a : X.Col p) (b : X.Col (p+1+1)) :
    Commute (shift u) (syndrome X p a b) := by
  have he := syndrome_repair X p 0 (-u) a b
  simp only [pauliRepair,neg_neg,clock_zero,one_mul,starLabel,smul_zero,add_zero,
    map_zero,map_neg,hu,neg_zero] at he
  exact he.symm

omit [NeZero N] in
theorem dual_exponent_closed (μ : LinearMap.ker (Y.boundary (p+1))) :
    X.d (p+1) (((-1 : ZMod N) ^ (p+1)) • Y.vartheta (p+1) μ.val) = 0 := by
  rw [map_smul,Y.map_boundary,LinearMap.mem_ker.mp μ.property,map_zero,smul_zero]

end
end PolymerGas.Thermal
