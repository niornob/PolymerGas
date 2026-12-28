import PolymerGas.Point.NearbyCount
import PolymerGas.Point.TorusDegree

/-! All contacts can be included in the same root neighborhoods used to detect linking. -/

namespace PolymerGas.Point
open Gas Cubical Activity
open scoped Classical
noncomputable section

variable {D L n : ℕ} [NeZero L]

omit [NeZero L] in
theorem site_projection (L : ℕ) (i : TorusSite D 0) :
    siteCube (reduceSite L i) = reduceCube L (siteCube i) := by
  rcases i with a | b | c <;> rfl

omit [NeZero L] in
theorem meet_in_reach {i j : TorusSite D L} (h : (spatialGraph D L).meet i j) (n : ℕ) :
    InReach n i j := by
  by_cases he : j = i
  · subst j
    exact fun _ => Span.refl _ _
  obtain ⟨x,rfl⟩ := reduce_site_onto i
  obtain ⟨y,⟨hxy,_⟩,rfl⟩ := lift_neighbor h he
  intro r
  rw [site_projection,site_projection]
  have hc := neighbor_coord hxy r
  let a := coord (siteCube x) r
  let b := coord (siteCube y) r
  change a - 2 ≤ b ∧ b ≤ a + 2 at hc
  change Span _ (a : ZMod L) (b : ZMod L)
  exact ⟨b-a,by omega,by omega,by rw [Int.cast_sub]; abel⟩

end
end PolymerGas.Point
