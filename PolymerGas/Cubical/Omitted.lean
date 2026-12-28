import PolymerGas.Cubical.BlockLocal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every omitted site is a codimension-one face of a counted horizontal
site. Counting both endpoints is an upper bound even at period one. -/
namespace PolymerGas.Cubical
open scoped Classical
noncomputable section

variable {d L m : ℕ} {p : ℤ}

theorem facet_form (a : Cell d L p) (b : Cell d L (p+1)) (h : IsFace a.val b.val) :
    ∃ (j : b.val.2) (u : Bool), a.val = face b.val j.val (if u then 1 else 0) := by
  have ha := a.property
  have hb := b.property
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show a.val.2.card < b.val.2.card by omega)
  have he : a.val.2 = b.val.2.erase i := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨h.1,hn⟩) ?_
    have := Finset.card_erase_add_one hi
    omega
  have hl (k : Fin d) (hk : k ≠ i) : a.val.1 k = b.val.1 k := by
    refine (h.2 k).resolve_right ?_
    rintro ⟨hkb,hka,_⟩
    exact hka (by rw [he]; exact Finset.mem_erase.mpr ⟨hk,hkb⟩)
  refine ⟨⟨i,hi⟩,decide (a.val.1 i ≠ b.val.1 i),Prod.ext ?_ he⟩
  funext k
  by_cases hk : k = i
  · subst k
    by_cases heq : a.val.1 i = b.val.1 i
    · simp [face,heq]
    · simpa [face,heq] using ((h.2 i).resolve_left heq).2.2
  · simpa [face,hk] using hl k hk

def facets : Site d L p m → Finset (Site d L p m)
  | .inr _ => ∅
  | .inl (i,b) => (Finset.univ : Finset (b.val.2 × Bool)).image fun u =>
    .inr (i,⟨face b.val u.1.val (if u.2 then 1 else 0), face_degree b _ u.1.property _⟩)

theorem facets_card (j : Site d L p m) : (facets j).card ≤ 2 * (p+1).toNat := by
  rcases j with ⟨i,b⟩ | ⟨i,a⟩
  · rw [facets]
    refine Finset.card_image_le.trans ?_
    have hb : b.val.2.card = (p+1).toNat := by simpa using congrArg Int.toNat b.property
    simp [Fintype.card_prod,hb,mul_comm]
  · simp [facets]

theorem omitted_facet {R : Type} [Zero R] {x : Site d L p m → R}
    {i} (hi : x i ≠ 0) (ho : retained x i = 0) :
    ∃ j, retained x j ≠ 0 ∧ horizontal j ∧ i ∈ facets j := by
  have hn : ¬ horizontal i := fun h => (retained_ne.mpr ⟨hi,.inl h⟩) ho
  have hk : ¬ Keep x i := fun h => (retained_ne.mpr ⟨hi,h⟩) ho
  obtain ⟨j,hj,hh,hc⟩ := not_not.mp (not_or.mp hk).2
  refine ⟨j,retained_ne.mpr ⟨hj,.inl hh⟩,hh,?_⟩
  rcases i with ⟨t,a⟩ | ⟨t,a⟩
  · exact (hn trivial).elim
  rcases j with ⟨s,b⟩ | ⟨s,b⟩
  · obtain ⟨ht,hf⟩ := hc
    change t = s at ht
    subst t
    obtain ⟨k,u,he⟩ := facet_form a b hf
    rw [facets]
    exact Finset.mem_image.mpr ⟨(k,u),Finset.mem_univ _,congrArg Sum.inr
      (Prod.ext rfl (Subtype.ext he.symm))⟩
  · exact False.elim hh

variable [NeZero L] [NeZero m] {R : Type} [Zero R]

def retainedVertical (x : Site d L p m → R) : ℕ :=
  ((sites (retained x)).filter fun i => ¬ horizontal i).card

def omittedSites (x : Site d L p m → R) : Finset (Site d L p m) :=
  (sites x).filter fun i => retained x i = 0

theorem omitted_bound (x : Site d L p m → R) :
    (omittedSites x).card ≤ 2 * (p+1).toNat * (retainedSize x - retainedVertical x) := by
  let H := (sites (retained x)).filter horizontal
  have sub : omittedSites x ⊆ H.biUnion facets := by
    intro i hi
    obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,hj,hh,hf⟩ := omitted_facet ((mem_sites i).mp hx) ho
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨(mem_sites _).mpr hj,hh⟩,hf⟩
  have he : H.card + retainedVertical x = retainedSize x :=
    Finset.card_filter_add_card_filter_not horizontal
  have ht : retainedSize x - retainedVertical x = H.card := by omega
  rw [ht, mul_comm _ H.card]
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul H facets _ (fun j _ => facets_card j))

end
end PolymerGas.Cubical
