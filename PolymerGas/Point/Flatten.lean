import PolymerGas.Point.Roster

/-! Forget the no-row cycle witnesses and the nested family subtypes. Each separated set of roster fields occurs exactly once. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]

abbrev TorusFamily (N D L : ℕ) [NeZero L] :=
  Compatible (torus (ZMod N) D L) (spatialGraph D L)

abbrev Member (N D L : ℕ) [NeZero L] :=
  (spatialGraph D L).Polymer (noRows (torus (ZMod N) D L))

def flatten (s : TorusFamily N D L) : Finset (TorusField N D L) := s.val.val.image Subtype.val

omit [NeZero N] in
theorem flatten_injective : Function.Injective (flatten (N := N) (D := D) (L := L)) := by
  intro s t h
  exact Subtype.ext (Subtype.ext (Finset.image_injective Subtype.val_injective h))

theorem flatten_subset (s : TorusFamily N D L) : flatten s ⊆ roster N D L := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨r,hr⟩ := Function.ne_iff.mp i.property.2.1
  exact mem_roster.mpr ⟨r,s.property i hi,i.property.2.2,hr,rfl,rfl,rfl⟩

omit [NeZero N] in
theorem flatten_separated (s : TorusFamily N D L) : Separated (flatten s) := by
  intro a ha b hb hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact s.val.property i hi j hj (fun he => hn (congrArg Subtype.val he))

theorem flatten_onto (s : Finset (TorusField N D L)) (hs : s ⊆ roster N D L) (hd : Separated s) :
    ∃ t : TorusFamily N D L, flatten t = s := by
  have hh (i : ↥s) := (mem_roster.mp (hs i.property)).choose_spec
  let f : ↥s → Member N D L := fun i =>
    ⟨i.val,(by funext e; exact nomatch e),fun h => (hh i).here (congrFun h _),(hh i).connected⟩
  let T := s.attach.image f
  have ha (a : Member N D L) (h : a ∈ T) : a.val ∈ s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact i.property
  have ht : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (spatialGraph D L).Apart a.val b.val :=
    fun a h b k hn => hd _ (ha _ h) _ (ha _ k) (fun e => hn (Subtype.ext e))
  refine ⟨⟨⟨T,ht⟩,fun a h => (mem_roster.mp (hs (ha _ h))).choose_spec.legal⟩,?_⟩
  ext a
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ha i hi
  · intro h
    rw [flatten,Finset.mem_image]
    have hm : f ⟨a,h⟩ ∈ T := Finset.mem_image_of_mem f (Finset.mem_attach _ _)
    exact ⟨f ⟨a,h⟩,hm,rfl⟩

end
end PolymerGas.Point
