import PolymerGas.Gas.BackgroundBound

/-! Proposition 4.1. The same positive gas controls each individual sector. -/

namespace PolymerGas.Gas
open Contact ZMod
open scoped Classical
noncomputable section

set_option synthInstance.maxSize 256

section

variable {N : ℕ} [Fact N.Prime] {X : Cellular (ZMod N)}
  (Y : Dual X) (p : ℤ)
  (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle)
  (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
  (G : Contact (Y.cell (p+1+1))) (H : Contact (X.cell (p+1)))
  (F : Link (Y.intersections p))
  (l : Module.Dual (ZMod N) (Y.presentation p).H)
  (k : Module.Dual (ZMod N) (X.presentation p).H)

def sectorTerm (s : G.Family (Y.bd (p+1+1))) (t : H.Family (X.bd p)) : ℂ :=
  stdAddChar (-(F.form a b)) *
    ((∏ i ∈ s.val, activityM F.form b asCycle (l.comp (Y.presentation p).proj)
        (polymerM Y p W G) i) *
      (∏ j ∈ t.val, activityE F.form a asCycle (k.comp (X.presentation p).proj)
        (polymerE (X := X) p V H) j) *
      ∏ i ∈ s.val, ∏ j ∈ t.val, cross F.form asCycle asCycle i j)

theorem sector_mass (s : G.Family (Y.bd (p+1+1))) (t : H.Family (X.bd p)) :
    ‖sectorTerm Y p a b W V G H F l k s t‖ =
      mass (polymerM Y p W G) s * mass (polymerE (X := X) p V H) t := by
  simp only [sectorTerm, mass, activityM, activityE, cross, norm_mul, norm_prod,
    AddChar.norm_apply, one_mul, mul_one, Finset.prod_const_one]

theorem sector_dominated :
    Dominated (polymerM Y p W G) (polymerE (X := X) p V H)
      (sectorTerm Y p a b W V G H F l k) :=
  fun s t => (sector_mass Y p a b W V G H F l k s t).le

theorem sector_sum :
    orderedSector Y p a b F W V G H l k =
      ∑ s, ∑ t, sectorTerm Y p a b W V G H F l k s t := by
  rw [← sector_ordered, sector, separated]
  simp only [Finset.mul_sum, sectorTerm]
  rfl

theorem sector_le :
    ‖orderedSector Y p a b F W V G H l k‖ ≤ positive (polymerM Y p W G) * positive (polymerE (X := X) p V H) := by
  rw [sector_sum]
  exact dominated_le _ _ _ (sector_dominated Y p a b W V G H F l k)

/-- A common bound for all extensions and both sector labels. -/
def SectorBound : Prop :=
  ∀ (F : Link (Y.intersections p))
    (l : Module.Dual (ZMod N) (Y.presentation p).H)
    (k : Module.Dual (ZMod N) (X.presentation p).H),
    ‖orderedSector Y p a b F W V G H l k‖ ≤ positive (polymerM Y p W G) * positive (polymerE (X := X) p V H)

theorem all_sectors_le : SectorBound Y p a b W V G H :=
  sector_le Y p a b W V G H

end

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
  (Y : Dual X) (p : ℤ)
  (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle)
  (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
  (G : Contact (Y.cell (p+1+1))) (H : Contact (X.cell (p+1)))

/-- Proposition 4.1. Primality is required only in the second conclusion. -/
theorem finite_volume_majorant (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    ‖normalized Y p a.val b.val W V‖ ≤ positive (polymerM Y p W G) * positive (polymerE (X := X) p V H) ∧
    ∀ [Fact N.Prime], SectorBound Y p a b W V G H :=
  ⟨background_le Y p a b W V G H hm he hw hv, by
    intro hp
    exact all_sectors_le Y p a b W V G H⟩

end
end PolymerGas.Gas
