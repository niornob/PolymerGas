import PolymerGas.Point.SmallExpansion

/-! Sum over subsets of a filter by forgetting subtype witnesses in the reverse direction. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

theorem restrict_roster {I : Type} [Fintype I] [DecidableEq I] (P : I → Prop) [DecidablePred P]
    (w : Finset I → ℂ) :
    (∑ s ∈ (Finset.univ.filter P).powerset, w s) =
      ∑ t : Finset {i // P i}, w (t.image Subtype.val) := by
  symm
  refine Finset.sum_bij (fun t _ => t.image Subtype.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t _
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩
  · exact fun _ _ _ _ he => Finset.image_injective Subtype.val_injective he
  · intro s hs
    let t := Finset.univ.filter (fun x : {i // P i} => x.val ∈ s)
    refine ⟨t,Finset.mem_univ _,?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hx).2
    · intro hi
      have hp := (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hi)).2
      exact Finset.mem_image.mpr ⟨⟨i,hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

end
end PolymerGas.Point
