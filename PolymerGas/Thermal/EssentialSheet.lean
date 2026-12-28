import PolymerGas.Thermal.MinimalCycle
import PolymerGas.Cubical.Translates

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L k : ℕ} [NeZero N] [NeZero L] [Nontrivial (ZMod N)]
    {p : ℤ}
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable (S : Directions D (p+1)) (y : Vertex D L)

omit [NeZero N] in
theorem sheet_obstruction :
    ¬ ∃ f, (X).boundary (p+1) f = Cubical.sheet (ZMod N) S y := by
  rintro ⟨f,hf⟩
  apply generator_ne (ZMod N) S y
  apply ((X).presentation p).proj_zero_iff _ |>.mpr
  exact ⟨f,Subtype.ext hf⟩

omit [NeZero N] in
theorem sheet_sites :
    (sites (Cubical.sheet (ZMod N) S y)).card = L^(p+1).toNat := by
  rw [occupied_mass,mass_card,sheet_card]

theorem sheet_connected :
    ((G).touch (p+1)).Connected (Cubical.sheet (ZMod N) S y) := by
  apply minimal_connected ((G).rows p) (sheet_cycle _ S y) (sheet_obstruction S y)
  intro w hw hlt
  rw [sheet_sites,occupied_mass] at hlt
  by_contra hn
  exact (not_lt_of_ge (nonbounding_mass w hw hn)) hlt

omit [NeZero N] in
theorem sheet_nonempty :
    ∃ i, Cubical.sheet (ZMod N) S y i ≠ 0 :=
  ⟨tile S y 0,by rw [sheet_tile]; exact one_ne_zero⟩

end
end PolymerGas.Thermal
