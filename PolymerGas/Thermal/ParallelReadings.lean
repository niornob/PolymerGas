import PolymerGas.Thermal.SheetFamilies
import PolymerGas.Thermal.Spacing

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Z" => dual (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)
local notation "D₀" => sectorRepair (N := N) h t hL
local notation "W" => dress (X) (k+1) (D₀)
local notation "E" => event (X) (k+1) (goodEvent h t)

variable {b : ℕ} (r : ℕ) (S : Directions D (((k+1:ℕ):ℤ)+1))
local notation "m" => 2*t+6+r

include hL in
/-- Every shift reading sees every clock reading with the same primitive
phase. Separation is needed only within each of the two families. -/
theorem parallel_readings (hl : b*(2*(m)+1) ≤ L) :
    HasReadings (I := (X).cell (((k+1:ℕ):ℤ)+1)) b (tube r) (E) := by
  obtain ⟨T,⟨j,hj⟩,⟨i⟩⟩ := sheet_directions (D := D) (p := k+1) (by omega)
  let x (l : Fin b) : T.val → ZMod L := fun _ => center L (m) l
  let y (l : Fin b) : Vertex D L := fun _ => center L (m) l
  refine ⟨_,_,shift_family (N := N) h t hL r T i hl,
    clock_family (N := N) h t hL r T j hj hl,?_⟩
  intro l n
  have he := dressed_mixed h t hL (clockCycle N T (y n)) (shiftCycle N T (x l))
  rw [oriented_phase N T (x l) (y n)] at he
  exact he

open Filter Topology

theorem readings_eventually (b : ℕ) {c : ℝ} (hc : 0 < c) (R : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (R L:ℝ)/L) atTop (𝓝 0)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      HasReadings (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1)) b (tube (R L))
        (event (torus (ZMod N) D L) (k+1) (goodEvent h (logCut D c L))) := by
  have hh := (((logCut_sublinear D hc).const_mul (2:ℝ)).add
    ((tendsto_const_nhds (x := (6:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))).add hr
  have ht : Tendsto (fun L : ℕ => ((2*logCut D c L+6+R L:ℕ):ℝ)/L) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc,
      mul_zero,zero_add] using hh
  filter_upwards [logCut_fits D hc,spacing_eventually b _ ht] with L hfit hs
  intro _
  exact parallel_readings h _ hfit (R L) hs

end
end PolymerGas.Thermal
