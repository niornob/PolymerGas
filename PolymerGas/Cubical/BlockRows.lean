import PolymerGas.Cubical.History
import PolymerGas.Cubical.Balanced

/-! Fine cells that contribute to one boundary equation belong to
equal or adjacent block sites, for either time alignment. -/
namespace PolymerGas.Cubical
open Spacetime
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} {d L M m : ℕ} [NeZero M] [NeZero m]
    {p : ℤ}

def Incident (X : Cellular R) (p : ℤ) (M : ℕ) (r : Spacetime.Cell X p M) :
    Spacetime.Cell X (p+1) M → Prop
  | .inl (i,b) => ∃ a, r = .inl (i,a) ∧ X.bd (p+1) a b ≠ 0
  | .inr (i,b) => (∃ a, r = .inr (i,a) ∧ X.bd p a b ≠ 0) ∨
      r = .inl (i,b) ∨ r = .inl (i+1,b)

theorem incident_of_entry (r : Spacetime.Cell X p M) (c : Spacetime.Cell X (p+1) M)
    (h : (product X M).bd p r c ≠ 0) : Incident X p M r c := by
  let f : Spacetime.Col X p M := fun a => if r = a then 1 else 0
  have he : D X p M f c ≠ 0 := by
    rw [← product_d, Cellular.d_apply]
    rw [Finset.sum_eq_single (show (product X M).cell p from r)]
    · simpa [f] using h
    · intro a _ ha
      simp [f,Ne.symm ha]
    · simp
  by_contra hn
  apply he
  rcases c with ⟨i,b⟩ | ⟨i,b⟩
  · rw [D_horizontal, Cellular.d_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : r = .inl (i,a)
    · rw [not_not.mp (fun hb => hn ⟨a,ha,hb⟩ : ¬ X.bd (p+1) a b ≠ 0),zero_mul]
    simp [f,ha]
  · rw [D_vertical, Cellular.d_apply]
    have h₀ : r ≠ .inl (i,b) := fun h => hn (.inr (.inl h))
    have h₁ : r ≠ .inl (i+1,b) := fun h => hn (.inr (.inr h))
    have hu : f (.inl (i,b)) = 0 := if_neg h₀
    have hv : f (.inl (i+1,b)) = 0 := if_neg h₁
    rw [hu,hv,sub_self,mul_zero,add_zero]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : r = .inr (i,a)
    · rw [not_not.mp (fun hb => hn (.inl ⟨a,ha,hb⟩) : ¬ X.bd p a b ≠ 0),zero_mul]
    simp [f,ha]

namespace Grid
variable (G : Grid X d L) (T : TimeBlocks M m) (incoming : Bool)

def fineContact (q : ℤ) : Gas.Contact (Spacetime.Cell X q M) where
  meet i j := (blockContact d L q m).meet (G.address T incoming i) (G.address T incoming j)
  self _ := (blockContact d L q m).self _
  symm := fun _ _ h => (blockContact d L q m).symm h

def sliceOf : Spacetime.Cell X p M → ZMod M
  | .inl (i,_) | .inr (i,_) => i

def stamp (incoming : Bool) (i : ZMod M) : ZMod M :=
  if incoming then i+1 else i-1

omit [NeZero m] in
theorem incident_site (r : Spacetime.Cell X p M) (c : Spacetime.Cell X (p+1) M)
    (h : Incident X p M r c) :
    IsFace (space (G.address T incoming r)) (space (G.address T incoming c)) ∧
    (block (G.address T incoming c) = block (G.address T incoming r) ∨
      block (G.address T incoming c) =
        T.owner (stamp incoming (sliceOf r))) := by
  rcases c with ⟨i,b⟩ | ⟨i,b⟩
  · obtain ⟨a,rfl,ha⟩ := h
    exact ⟨G.faces _ _ _ ha,.inl rfl⟩
  · rcases h with ⟨a,rfl,ha⟩ | rfl | rfl
    · exact ⟨G.faces _ _ _ ha,.inl rfl⟩
    · refine ⟨IsFace.refl _,?_⟩
      cases incoming
      · exact .inl rfl
      · exact .inr rfl
    · refine ⟨IsFace.refl _,?_⟩
      cases incoming
      · right
        change T.owner i = T.owner (i+1-1)
        rw [add_sub_cancel_right]
      · exact .inl rfl

theorem stamp_near (r : Spacetime.Cell X p M) :
    Nearby (block (G.address T incoming r))
      (T.owner (stamp incoming (sliceOf r))) := by
  have next (i : ZMod M) : Nearby (T.owner i) (T.owner (i+1)) :=
    (T.owner_next i).imp_right Or.inl
  have prev (i : ZMod M) : Nearby (T.owner i) (T.owner (i-1)) := by
    simpa only [sub_add_cancel] using (next (i-1)).flip
  rcases r with ⟨i,b⟩ | ⟨i,a⟩ <;> cases incoming
  · exact prev i
  · exact next i
  · exact prev i
  · exact .inl rfl

theorem block_rows (p : ℤ) :
    (G.fineContact T incoming (p+1)).LocalRows ((product X M).bd p) := by
  intro r i j hi hj
  obtain ⟨ha,hb⟩ := G.incident_site T incoming r i (incident_of_entry r i hi)
  obtain ⟨hc,hd⟩ := G.incident_site T incoming r j (incident_of_entry r j hj)
  refine ⟨?_,_,ha,hc⟩
  have h := G.stamp_near T incoming r
  rcases hb with hb | hb <;> rcases hd with hd | hd <;> rw [hb,hd]
  · exact .inl rfl
  · exact h
  · exact h.flip
  · exact .inl rfl

omit [NeZero m] in
theorem history_connected {q : ℤ} {z : Spacetime.Col X q M}
    (hc : (G.fineContact T incoming q).Connected z) :
    (blockContact d L q m).Connected (G.history T incoming z) := by
  refine connected_retract (G.address T incoming) ?_ ?_ hc
  · intro i j h
    exact ⟨(G.history_ne T incoming z _).mpr ⟨i,h.1,rfl⟩,
      (G.history_ne T incoming z _).mpr ⟨j,h.2.1,rfl⟩,h.2.2⟩
  · intro i hi
    exact (G.history_ne T incoming z i).mp hi

end Grid
end
end PolymerGas.Cubical
