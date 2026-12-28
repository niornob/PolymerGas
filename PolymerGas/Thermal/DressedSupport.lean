import PolymerGas.Thermal.DualRadius
import PolymerGas.Thermal.TensorSupport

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

omit [NeZero L] in
theorem eigen_mono {I : Type} [Fintype I] {S T : Finset I} {B} {U : Op N I}
    (he : LocalEigen S B U) (hst : S ⊆ T) : LocalEigen T B U := by
  obtain ⟨f,hf,h⟩ := he
  exact ⟨f,hf,fun x y hxy => h x y (fun i hi => hxy i (hst hi))⟩

theorem shift_support (u : (X).Col (((k+1:ℕ):ℤ)+1)) :
    OnSites (tube (2*t+6) (sites u)) ((W) (shift u)) := by
  apply wave_support
  apply eigen_mono (dressed_shift_local h t hL u)
  intro b hb
  obtain ⟨a,ha,he⟩ := readSupport_radius (G) (p := k) t u hb
  exact mem_tube.mpr ⟨a,ha,fun j => (he j).mono (by omega)⟩

theorem clock_support (v : (X).Col (((k+1:ℕ):ℤ)+1)) :
    OnSites (tube (2*t+6) (sites v)) ((W) (clock v)) :=
  basis_support _ _ (eigen_mono (dressed_clock_local h t hL v) (dual_read_radius h t v))

end
end PolymerGas.Thermal
