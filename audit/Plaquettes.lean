import PolymerGas

#check PolymerGas.Gauge.boundaryColumn
#print PolymerGas.Gauge.boundaryColumn
#check PolymerGas.Gauge.columnSpace
#print PolymerGas.Gauge.columnSpace
#check PolymerGas.Gauge.openBoundary_single
#print PolymerGas.Gauge.openBoundary_single
#print axioms PolymerGas.Gauge.openBoundary_single
#check PolymerGas.Gauge.columnSpace_eq_range
#print PolymerGas.Gauge.columnSpace_eq_range
#print axioms PolymerGas.Gauge.columnSpace_eq_range
#check PolymerGas.Gauge.columnSpace_eq_bot_of_isEmpty
#print PolymerGas.Gauge.columnSpace_eq_bot_of_isEmpty
#print axioms PolymerGas.Gauge.columnSpace_eq_bot_of_isEmpty
#check PolymerGas.Gauge.columnSpace_mono
#print PolymerGas.Gauge.columnSpace_mono
#print axioms PolymerGas.Gauge.columnSpace_mono
#check PolymerGas.Gauge.columnSpace_sup
#print PolymerGas.Gauge.columnSpace_sup
#print axioms PolymerGas.Gauge.columnSpace_sup
#check PolymerGas.Gauge.openRank
#print PolymerGas.Gauge.openRank
#check PolymerGas.Gauge.betti_add_openRank
#print PolymerGas.Gauge.betti_add_openRank
#print axioms PolymerGas.Gauge.betti_add_openRank
#check PolymerGas.Gauge.image_mono
#print PolymerGas.Gauge.image_mono
#print axioms PolymerGas.Gauge.image_mono
#check PolymerGas.Gauge.image_ne_bot_mono
#print PolymerGas.Gauge.image_ne_bot_mono
#print axioms PolymerGas.Gauge.image_ne_bot_mono
#check PolymerGas.Gauge.image_eq_top_mono
#print PolymerGas.Gauge.image_eq_top_mono
#print axioms PolymerGas.Gauge.image_eq_top_mono
#check PolymerGas.Gauge.logOdds
#print PolymerGas.Gauge.logOdds
#check PolymerGas.Gauge.logOdds_lt
#print PolymerGas.Gauge.logOdds_lt
#print axioms PolymerGas.Gauge.logOdds_lt
#check PolymerGas.Gauge.lt_logOdds
#print PolymerGas.Gauge.lt_logOdds
#print axioms PolymerGas.Gauge.lt_logOdds
#check PolymerGas.Gauge.open_strict
#print PolymerGas.Gauge.open_strict
#print axioms PolymerGas.Gauge.open_strict
#check PolymerGas.Gauge.openCount
#print PolymerGas.Gauge.openCount
#check PolymerGas.Gauge.oddsWeight
#print PolymerGas.Gauge.oddsWeight
#check PolymerGas.Gauge.oddsLaw
#print PolymerGas.Gauge.oddsLaw
#check PolymerGas.Gauge.oddsWeight_pos
#print PolymerGas.Gauge.oddsWeight_pos
#print axioms PolymerGas.Gauge.oddsWeight_pos
#check PolymerGas.Gauge.oddsLaw_pos
#print PolymerGas.Gauge.oddsLaw_pos
#print axioms PolymerGas.Gauge.oddsLaw_pos
#check PolymerGas.Gauge.oddsLaw_total
#print PolymerGas.Gauge.oddsLaw_total
#print axioms PolymerGas.Gauge.oddsLaw_total
#check PolymerGas.Gauge.clusterWeight_odds
#print PolymerGas.Gauge.clusterWeight_odds
#print axioms PolymerGas.Gauge.clusterWeight_odds
#check PolymerGas.Gauge.oddsLaw_eq_prcm
#print PolymerGas.Gauge.oddsLaw_eq_prcm
#print axioms PolymerGas.Gauge.oddsLaw_eq_prcm
#check PolymerGas.Gauge.openRank_submodular
#print PolymerGas.Gauge.openRank_submodular
#print axioms PolymerGas.Gauge.openRank_submodular
#check PolymerGas.Gauge.betti_supermodular
#print PolymerGas.Gauge.betti_supermodular
#print axioms PolymerGas.Gauge.betti_supermodular
#check PolymerGas.Gauge.openCount_modular
#print PolymerGas.Gauge.openCount_modular
#print axioms PolymerGas.Gauge.openCount_modular
#check PolymerGas.Gauge.oddsWeight_lattice
#print PolymerGas.Gauge.oddsWeight_lattice
#print axioms PolymerGas.Gauge.oddsWeight_lattice
#check PolymerGas.Gauge.oddsLaw_lattice
#print PolymerGas.Gauge.oddsLaw_lattice
#print axioms PolymerGas.Gauge.oddsLaw_lattice
#check PolymerGas.Gauge.oddsLaw_fkg
#print PolymerGas.Gauge.oddsLaw_fkg
#print axioms PolymerGas.Gauge.oddsLaw_fkg

#check PolymerGas.Gauge.openCount_eq_card
#print PolymerGas.Gauge.openCount_eq_card
#print axioms PolymerGas.Gauge.openCount_eq_card
#check PolymerGas.Gauge.image_bot
#print PolymerGas.Gauge.image_bot
#print axioms PolymerGas.Gauge.image_bot
#check PolymerGas.Gauge.image_top
#print PolymerGas.Gauge.image_top
#print axioms PolymerGas.Gauge.image_top

namespace PolymerGas.Review
open Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)

example : openCount X p ⊥ = 0 := by simp [openCount]
example : openCount X p ⊤ = Fintype.card (X.cell (p+1+1)) := by simp [openCount]

example : openRank X p ⊥ = 0 := by
  haveI : IsEmpty (OpenCells X p ⊥) := ⟨fun c => by simpa using c.property⟩
  have h := (columnSpace_eq_range X p ⊥).symm.trans (columnSpace_eq_bot_of_isEmpty X p ⊥)
  unfold openRank
  rw [h]
  exact finrank_bot _ _

example : image X p ⊥ = ⊥ ∧ image X p ⊤ = ⊤ := ⟨image_bot X p, image_top X p⟩

example (y z : OpenSet X p) (u : ℝ) :
    oddsLaw u X p y * oddsLaw u X p z ≤
      oddsLaw u X p (y ⊓ z) * oddsLaw u X p (y ⊔ z) :=
  oddsLaw_lattice X p y z u

example (t : ℝ) (ht : 0 < t) :
    oddsLaw (logOdds (openProb t)) (middle 3 0 0) 0 = prcm t (middle 3 0 0) 0 :=
  oddsLaw_eq_prcm _ _ ht

example {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (logOdds x < Real.log (Real.sqrt 3) ↔ x < selfDual 3) ∧
    (Real.log (Real.sqrt 3) < logOdds x ↔ selfDual 3 < x) := by
  simp only [selfDual, Nat.cast_ofNat]
  exact ⟨logOdds_lt hx hx' (by positivity), lt_logOdds hx hx' (by positivity)⟩

end
end PolymerGas.Review
