import PolymerGas.Thermal.SheetAxes
import PolymerGas.Thermal.ReadingFamily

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

theorem clock_family (j : Fin D) (hj : j ∉ S.val) (hl : b*(2*(m)+1) ≤ L) :
    ReadingFamily (I := (X).cell (((k+1:ℕ):ℤ)+1)) (tube r) (E) (fun i : Fin b =>
      (W) (wilson (X) (k+1) (clockCycle N S (fun _ => center L (m) i)).val)) := by
  let y (i : Fin b) : Vertex D L := fun _ => center L (m) i
  let a (i : Fin b) := clockCycle N S (y i)
  refine ⟨?_,?_,?_,fun i => tube (2*t+6) (sites (a i).val),?_,?_⟩
  · exact fun i => dressed_wilson_laws h t hL (a i)
  · exact fun i l => dressed_wilson_commute h t hL (a i) (a l)
  · exact fun i l => dressed_wilson_class h t hL (a i) (a l) (clockCycle_class N S (y i) (y l))
  · intro i
    convert clock_support h t hL (a i).val using 1
  exact separated_tubes (fun i => sites (a i).val) j (2*t+6) r
    (fun i => clock_axis N S j hj (y i)) hl

theorem shift_family (j : S.val) (hl : b*(2*(m)+1) ≤ L) :
    ReadingFamily (I := (X).cell (((k+1:ℕ):ℤ)+1)) (tube r) (E) (fun i : Fin b =>
      (W) (thooft (k+1) (Z) (shiftCycle N S (fun _ => center L (m) i)).val)) := by
  let x (i : Fin b) : S.val → ZMod L := fun _ => center L (m) i
  let a (i : Fin b) := shiftCycle N S (x i)
  refine ⟨?_,?_,?_,fun i => tube (2*t+6) (sites (shiftExponent N S (x i))),?_,?_⟩
  · exact fun i => dressed_thooft_laws h t hL (a i)
  · exact fun i l => dressed_thooft_commute h t hL (a i) (a l)
  · exact fun i l => dressed_thooft_class h t hL (a i) (a l) (shiftCycle_class N S (x i) (x l))
  · intro i
    convert shift_support h t hL (shiftExponent N S (x i)) using 1
  exact separated_tubes (fun i => sites (shiftExponent N S (x i))) j.val (2*t+6) r
    (fun i => shift_axis N S j (x i)) hl

end
end PolymerGas.Thermal
