import PolymerGas.Activity.PairedRoster
import PolymerGas.Thermal.Visible
import PolymerGas.Thermal.ReadCut

/-! The two species use their own spatial closure contacts. On the dual
grid the sign can change, while the incident slab is always the previous one. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Duality Spacetime

variable {N M m D L k q : ℕ} [NeZero M] [NeZero m] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (T : TimeBlocks M m) (r : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

def dualRead (b : (X).Col ((k:ℤ)+1+1+1)) : (Y).Col (q+1) :=
  fun a => b ((matching (dual (ZMod N) D L) D ((k:ℤ)+1+1+1) (q+1) (by omega)).symm a)

def componentEvent :
    Set ((X).Col ((k:ℤ)+1) × (X).Col ((k:ℤ)+1+1+1)) :=
  {z | HasComponent ((G).touch ((k:ℤ)+1)) r z.1 ∨
       HasComponent ((H).touch (q+1)) r (dualRead h z.2)}

omit [NeZero m] in
theorem dual_cut (y : Spacetime.Col (Y) (q+1) M) :
    HasComponent ((H).touch (q+1)) r
        (dualRead h (fun a => unpair h y (.inl (0,a)))) ↔
      Witness (H) true r y := by
  apply component_congr
  intro a
  let A := matching (dual (ZMod N) D L) D ((k:ℤ)+1+1+1) (q+1) (by omega)
  obtain ⟨b, rfl⟩ := A.surjective a
  let z := unpair h y
  have he : aligned (dual (ZMod N) D L) D M ((k:ℤ)+1+1) (q+1) h z = y :=
    LinearEquiv.apply_symm_apply _ _
  change z (.inl (0,A.symm (A b))) ≠ 0 ↔ y (.inr (0-1,A b)) ≠ 0
  rw [A.symm_apply_apply, ← he, aligned_vertical]
  split <;> simp

variable (s : Full (primalGrid (ZMod N) D L) T false k) (t : Full (orientedGrid (ZMod N) D L) T true q)

theorem cut_event :
    @readCut N (X) (k+1) M (unpair h (Contact.assemble t).val)
      (Contact.assemble s).val ∈ componentEvent h r ↔
    (∃ x ∈ visibleRoster (G) T false r s, Witness (p := k) (G) false r x) ∨
    (∃ y ∈ visibleRoster (H) T true r t, Witness (p := q) (H) true r y) := by
  change Witness (G) false r (Contact.assemble s).val ∨
    HasComponent ((H).touch (q+1)) r
      (dualRead h (fun a => unpair h (Contact.assemble t).val (.inl (0,a)))) ↔ _
  rw [dual_cut, witness_roster (G) T false r Function.injective_id (by omega) s,
    witness_roster (H) T true r (gridCell (ZMod N) D L _).symm.injective (by omega) t]

end
end PolymerGas.Thermal
