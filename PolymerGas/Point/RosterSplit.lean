import PolymerGas.Point.RestrictRoster
import PolymerGas.Point.SplitRoster
import PolymerGas.Point.Roster

/-! The large fields remain outer summation indices. The inner sum is over sets of small labels. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {A : Finset (TorusField N D L)}

def combined (A : Finset (TorusField N D L)) (s : Finset (SmallLabel N D L)) :=
  A ∪ s.image Subtype.val

theorem big_subset (hA : A ⊆ bigRoster N D L) : A ⊆ roster N D L :=
  hA.trans (Finset.filter_subset _ _)

theorem combined_subset (hA : A ⊆ bigRoster N D L) (s : Finset (SmallLabel N D L)) :
    combined A s ⊆ roster N D L := by
  intro x hx
  rcases Finset.mem_union.mp hx with ha | hs
  · exact big_subset hA ha
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hs
  exact mem_roster.mpr y.property.1

theorem big_disjoint (hA : A ⊆ bigRoster N D L) (s : Finset (SmallLabel N D L)) :
    Disjoint A (s.image Subtype.val) := by
  refine Finset.disjoint_left.mpr fun x hx hs => ?_
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hs
  exact y.property.2 (mem_big.mp (hA hx)).2

theorem roster_split (w : Finset (TorusField N D L) → ℂ) :
    (∑ u ∈ (roster N D L).powerset, w u) =
      ∑ A ∈ (bigRoster N D L).powerset, ∑ s : Finset (SmallLabel N D L), w (combined A s) := by
  let P := fun x : TorusField N D L => (∃ r, AtRoot r x) ∧ ¬ Large x
  let S := Finset.univ.filter P
  have he : roster N D L = bigRoster N D L ∪ S := by
    ext x
    rw [Finset.mem_union,mem_roster,mem_big,Finset.mem_filter]
    unfold P
    simp only [Finset.mem_univ,true_and]
    tauto
  have hd : Disjoint (bigRoster N D L) S := by
    exact Finset.disjoint_left.mpr fun _ hb hs =>
      (Finset.mem_filter.mp hs).2.2 (mem_big.mp hb).2
  rw [he,split_roster _ _ hd]
  exact Finset.sum_congr rfl fun A _ => restrict_roster P (fun t => w (A ∪ t))

end
end PolymerGas.Point
