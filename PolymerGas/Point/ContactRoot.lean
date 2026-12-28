import PolymerGas.Point.MovingRoots
import PolymerGas.Point.ContactSpan

/-! A vertex of the test support cannot be the site of a contact with a pure face polymer. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {a x : TorusField N D L}

def testSites (a x : TorusField N D L) :=
  if Pure x then coreSites (profileOf a) else footprint (profileOf a)

def Located (a x : TorusField N D L) := ∃ i ∈ testSites a x, ∃ j,
    x j ≠ 0 ∧ InReach (extent x) i j

theorem core_test {i : TorusSite D L} (hi : i ∈ coreSites (profileOf a)) :
    i ∈ testSites a x := by
  unfold testSites
  split
  · exact hi
  rw [footprint_eq]
  unfold coreSites at hi
  rcases i with v | u
  · exact False.elim (Finset.notMem_empty _ (Finset.inl_mem_disjSum.mp hi))
  · exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp hi)

theorem pure_site {j : TorusSite D L} (h : Pure x) (hj : live (profileOf x) j) :
    ∃ c : Tile D L, j = .inr (.inr c) := by
  rcases j with v | b | c
  · have he := Finset.card_eq_zero.mp h.2
    have hm : v ∈ occupied (profileOf x).vertex := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [he] at hm
    contradiction
  · have he := Finset.card_eq_zero.mp h.1
    change b ∈ (profileOf x).links at hj
    rw [he] at hj
    contradiction
  · exact ⟨c,rfl⟩

theorem contact_location (ha : Legal (torus (ZMod N) D L) a)
    (hx : Legal (torus (ZMod N) D L) x) (h : ¬ (spatialGraph D L).Apart a x) :
    Located a x := by
  unfold Contact.Apart at h
  push Not at h
  obtain ⟨i,j,hi,hj,hm⟩ := h
  refine ⟨i,?_,j,hj,meet_in_reach hm _⟩
  have hia := (profile_live ha i).mpr hi
  unfold testSites
  split
  · next hp =>
      obtain ⟨c,rfl⟩ := pure_site hp ((profile_live hx j).mpr hj)
      exact face_leader hia hm
  · exact (mem_footprint _ _).mpr hia

end
end PolymerGas.Point
