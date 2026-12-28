import PolymerGas.Duality.DualWinding
import PolymerGas.Gas.Closed

/-! The two fixed sectors of the gas can be tested using the two
winding components of each species. Both mixed classes are allowed. -/
namespace PolymerGas.Gas
open Spacetime Duality
noncomputable section

variable {N M : ℕ} [NeZero M] {X : Cellular (ZMod N)} (p : ℤ)

def electricWinding (i : ZMod M) (z : ((product X M).presentation p).Cycle) :=
  kunneth X p i (((product X M).presentation p).proj z)

theorem electric_winding_iff (i : ZMod M) (z a : ((product X M).presentation p).Cycle) :
    z.val ∈ electricClass (product X M) p a.val ↔
      electricWinding p i z = electricWinding p i a := by
  unfold electricWinding
  rw [(kunneth X p i).injective.eq_iff, electricClass_iff]
  constructor
  · rintro ⟨w,he,hw⟩
    exact (show w = z from Subtype.ext he) ▸ hw
  · exact fun hz => ⟨z,rfl,hz⟩

theorem electric_cut (i j : ZMod M) (z : ((product X M).presentation p).Cycle) :
    electricWinding p i z = electricWinding p j z := by
  apply Prod.ext
  · rfl
  · exact LinearMap.congr_fun (cut_independent X p i j) _

variable (Y : Dual X) (d : ℕ) (q : ℤ) (h : p+1+1+1+(q+1) = d)

def magneticWinding (i : ZMod M) (z : ((productDual X M).presentation p).Cycle) :=
  dualKunneth Y d M p q h i (((productDual X M).presentation p).proj z)

theorem magnetic_winding_iff (i : ZMod M) (z a : ((productDual X M).presentation p).Cycle) :
    z.val ∈ magneticClass (productDual X M) p a.val ↔
      magneticWinding p Y d q h i z = magneticWinding p Y d q h i a := by
  unfold magneticWinding
  rw [(dualKunneth Y d M p q h i).injective.eq_iff, magneticClass_iff]
  constructor
  · rintro ⟨w,he,hw⟩
    exact (show w = z from Subtype.ext he) ▸ hw
  · exact fun hz => ⟨z,rfl,hz⟩

theorem magnetic_cut (i j : ZMod M) (z : ((productDual X M).presentation p).Cycle) :
    magneticWinding p Y d q h i z = magneticWinding p Y d q h j z := by
  apply Prod.ext
  · rfl
  · exact dual_cut_independent Y d M p q h i j _

theorem winding_sectors (i j : ZMod M) (z a : ((productDual X M).presentation p).Cycle)
    (w b : ((product X M).presentation p).Cycle) :
    (z.val ∈ magneticClass (productDual X M) p a.val ∧
      w.val ∈ electricClass (product X M) p b.val) ↔
    (magneticWinding p Y d q h i z = magneticWinding p Y d q h j a ∧
      electricWinding p i w = electricWinding p j b) := by
  rw [magnetic_cut p Y d q h i j z,electric_cut p i j w,
    magnetic_winding_iff p Y d q h j,electric_winding_iff p j]

end
end PolymerGas.Gas
