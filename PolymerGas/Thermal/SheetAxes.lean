import PolymerGas.Thermal.OrientedSheets
import PolymerGas.Thermal.TorusTube

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Cubical Quantum Activity
variable {D L p : ℕ} [NeZero L] (N : ℕ)
    (S : Directions D ((p:ℤ)+1))
local notation "X" => torus (ZMod N) D L
local notation "Z" => dual (ZMod N) D L

def shiftExponent (x : S.val → ZMod L) : (X).Col ((p:ℤ)+1) :=
  ((-1 : ZMod N)^(p+1)) • (Z).vartheta ((p:ℤ)+1) (shiftCycle N S x).val

theorem clock_axis (j : Fin D) (hj : j ∉ S.val) (y : Vertex D L) :
    ∀ a ∈ sites (clockCycle N S y).val, a.val.1 j = y j := by
  intro a ha
  by_contra hn
  apply (mem_sites _).mp ha
  apply Finset.sum_eq_zero
  intro x _
  apply if_neg
  rintro rfl
  exact hn (by simp [tile,embed,hj])

theorem shift_axis (j : S.val) (x : S.val → ZMod L) :
    ∀ a ∈ sites (shiftExponent N S x), a.val.1 j.val = x j := by
  intro a ha
  by_contra hn
  apply (mem_sites _).mp ha
  have he : restrict S.val a.val.1 ≠ x := fun h => hn (congrFun h j)
  simp only [shiftExponent,shiftCycle,map_smul,dualSheet,LinearEquiv.apply_symm_apply,
    Pi.smul_apply,probe]
  rw [if_neg (fun h => he h.2),smul_zero,smul_zero]

theorem sheet_directions {D p : ℕ} (hp : p+1 < D) :
    ∃ S : Directions D ((p:ℤ)+1), (∃ i : Fin D, i ∉ S.val) ∧ Nonempty S.val := by
  obtain ⟨S,i,hi⟩ := transverse_choice hp
  have hh := S.property
  have hc : 0 < S.val.card := by omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hc
  exact ⟨S,⟨i,hi⟩,⟨⟨j,hj⟩⟩⟩

end
end PolymerGas.Thermal
