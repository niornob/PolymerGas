import PolymerGas.Cubical.ShortPath
import PolymerGas.Cubical.Neighbor
import PolymerGas.Cubical.ReachMap

/-! Block sites for degree p+1. A vertical site may be omitted from
the count when a horizontal site in the same block contains it. -/
namespace PolymerGas.Cubical
open scoped Classical
noncomputable section

abbrev Site (d L : ℕ) (p : ℤ) (m : ℕ) :=
  (ZMod m × Cell d L (p+1)) ⊕ (ZMod m × Cell d L p)

variable {d L m : ℕ} {p : ℤ} {R : Type} [Zero R]

def block : Site d L p m → ZMod m
  | .inl (i,_) | .inr (i,_) => i

def space : Site d L p m → Cube d L
  | .inl (_,c) => c.val
  | .inr (_,c) => c.val

def horizontal : Site d L p m → Prop
  | .inl _ => True
  | .inr _ => False

theorem Nearby.flip {i j : ZMod m} (h : Nearby i j) : Nearby j i := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (add_sub_cancel_right _ _).symm)
  · exact .inr (.inl (sub_add_cancel _ _).symm)

def blockContact (d L : ℕ) (p : ℤ) (m : ℕ) : Gas.Contact (Site d L p m) where
  meet i j := Nearby (block i) (block j) ∧ ∃ c, IsFace c (space i) ∧ IsFace c (space j)
  self i := ⟨.inl rfl, space i, IsFace.refl _, IsFace.refl _⟩
  symm := by
    rintro i j ⟨h,c,hi,hj⟩
    exact ⟨h.flip,c,hj,hi⟩

def Covers (i j : Site d L p m) : Prop :=
  block i = block j ∧ IsFace (space i) (space j)

theorem Covers.contact {i j u v : Site d L p m} (hi : Covers i u) (hj : Covers j v)
    (h : (blockContact d L p m).meet i j) : (blockContact d L p m).meet u v := by
  obtain ⟨ht,c,ha,hb⟩ := h
  rw [hi.1,hj.1] at ht
  exact ⟨ht,c,ha.trans hi.2,hb.trans hj.2⟩

def Keep (x : Site d L p m → R) (i : Site d L p m) : Prop :=
  horizontal i ∨ ¬ ∃ j, x j ≠ 0 ∧ horizontal j ∧ Covers i j

def retained (x : Site d L p m → R) (i : Site d L p m) : R :=
  if Keep x i then x i else 0

theorem retained_ne {x : Site d L p m → R} {i} :
    retained x i ≠ 0 ↔ x i ≠ 0 ∧ Keep x i := by
  by_cases h : Keep x i <;> simp [retained,h]

theorem retained_cover {x : Site d L p m → R} {i} (hi : x i ≠ 0) :
    ∃ j, retained x j ≠ 0 ∧ Covers i j := by
  by_cases h : Keep x i
  · exact ⟨i,retained_ne.mpr ⟨hi,h⟩,rfl,IsFace.refl _⟩
  obtain ⟨j,hj,hhor,hc⟩ := not_not.mp (not_or.mp h).2
  exact ⟨j,retained_ne.mpr ⟨hj,.inl hhor⟩,hc⟩

theorem retained_connected {x : Site d L p m → R} (hc : (blockContact d L p m).Connected x) :
    (blockContact d L p m).Connected (retained x) := by
  have aux (i) : ∃ j, (retained x i ≠ 0 → j = i) ∧
      (x i ≠ 0 → retained x j ≠ 0 ∧ Covers i j) := by
    by_cases h : retained x i ≠ 0
    · exact ⟨i,fun _ => rfl,fun _ => ⟨h,rfl,IsFace.refl _⟩⟩
    by_cases hi : x i ≠ 0
    · obtain ⟨j,hj⟩ := retained_cover hi
      exact ⟨j,fun hn => (h hn).elim,fun _ => hj⟩
    exact ⟨i,fun _ => rfl,fun hn => (hi hn).elim⟩
  choose f hf hg using aux
  refine connected_retract f ?_ ?_ hc
  · intro i j h
    obtain ⟨hu,hu'⟩ := hg i h.1
    obtain ⟨hv,hv'⟩ := hg j h.2.1
    exact ⟨hu,hv,hu'.contact hv' h.2.2⟩
  · intro i hi
    exact ⟨i,(retained_ne.mp hi).1,hf i hi⟩

end
end PolymerGas.Cubical
