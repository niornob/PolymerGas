import PolymerGas.Activity.Roster

/-! Reindex the complete unordered family sum. No ordering factorials enter. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)}

theorem split_sum (G : Grid X D L) (T : TimeBlocks M m) (d : Bool) (p : ℤ)
    (F : Finset (Spacetime.Col X (p+1) M) → ℂ) :
    ∑ r : Full G T d p, F (roster r) =
      ∑ S ∈ (large G T d p).powerset, ∑ s : Little G T d p,
        if Good (Apart G T d p) (joined S s) then F (joined S s) else 0 := by
  let U := (large G T d p).powerset ×ˢ (Finset.univ : Finset (Little G T d p))
  let V := U.filter fun a => Good (Apart G T d p) (joined a.1 a.2)
  have hl (a) (ha : a ∈ V) : a.1 ⊆ large G T d p :=
    Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
  choose r hr using fun a ha => joined_full (hl a ha) a.2 (Finset.mem_filter.mp ha).2
  symm
  rw [← Finset.sum_product']
  change (∑ a ∈ U, if Good (Apart G T d p) (joined a.1 a.2) then F (joined a.1 a.2) else 0) = _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij r (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb he
    have hh := joined_unique (hl a ha) (hl b hb) a.2 b.2
      ((hr a ha).symm.trans ((congrArg roster he).trans (hr b hb)))
    exact Prod.ext hh.1 hh.2
  · intro t _
    obtain ⟨S,hS,s,he⟩ := roster_split t
    have hv : (S,s) ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS,Finset.mem_univ _⟩,
        show Good _ (joined S s) by rw [he]; exact roster_good t⟩
    exact ⟨(S,s),hv,roster_injective ((hr _ hv).trans he)⟩
  · exact fun a ha => congrArg F (hr a ha).symm

end
end PolymerGas.Activity
