import PolymerGas.Point.SmallExpansion

/-! All nonempty connected legal fields, before splitting by the large cutoff. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

def roster (N D L : ℕ) [NeZero N] [NeZero L] : Finset (TorusField N D L) :=
  Finset.univ.filter fun a => ∃ r, AtRoot r a

def bigRoster (N D L : ℕ) [NeZero N] [NeZero L] := (roster N D L).filter Large

def Separated (s : Finset (TorusField N D L)) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (spatialGraph D L).Apart a b

theorem mem_roster : a ∈ roster N D L ↔ ∃ r, AtRoot r a := by simp [roster]

theorem mem_big : a ∈ bigRoster N D L ↔ (∃ r, AtRoot r a) ∧ Large a := by
  rw [bigRoster,Finset.mem_filter,mem_roster]

theorem roster_legal {s : Finset (TorusField N D L)} (hs : s ⊆ roster N D L)
    (hd : Separated s) : Legal (torus (ZMod N) D L) (∑ a ∈ s, a) :=
  legal_union _ s id (fun _ ha => (mem_roster.mp (hs ha)).choose_spec.legal) hd

omit [NeZero N] [NeZero L] in
theorem apart_reverse {a x : TorusSite D L → Mark N} (h : (spatialGraph D L).Apart a x) : (spatialGraph D L).Apart x a :=
  fun i j hi hj hm => h j i hj hi ((spatialGraph D L).symm hm)

omit [NeZero N] in
theorem separated_insert {s : Finset (TorusField N D L)} (hx : x ∉ s) :
    Separated (insert x s) ↔ Separated s ∧ ∀ a ∈ s, (spatialGraph D L).Apart a x := by
  constructor
  · intro h
    have hs := Finset.subset_insert x s
    exact ⟨fun a ha b hb => h a (hs ha) b (hs hb),
      fun a ha => h a (hs ha) x (Finset.mem_insert_self _ _) (fun e => hx (e ▸ ha))⟩
  · rintro ⟨hs,hx⟩ a ha b hb hne
    rcases Finset.mem_insert.mp ha with ea | ha'
    · subst a
      exact apart_reverse (hx _ ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hne)))
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · subst b
        exact hx _ ha'
      · exact hs a ha' b hb' hne

end
end PolymerGas.Point
