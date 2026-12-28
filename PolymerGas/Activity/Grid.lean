import PolymerGas.Activity.Fine
import PolymerGas.Cubical.Omitted
import PolymerGas.Cubical.SmallFilling

/-! Identify the prescribed retained sites with the full fine-label history
used by the cubical localization and filling theorems. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] {X : Cellular (ZMod N)}
    {p : ℤ} (G : Grid X D L) (U : Finset (Site D L (p+1) m))

def horizontals := Finset.univ.filter fun j : ZMod m × X.cell (p+1+1) =>
  Sum.inl (j.1,G.coord _ j.2) ∈ U

def verticals (a : X.cell (p+1)) :=
  Finset.univ.filter fun b => Sum.inr (b,G.coord _ a) ∈ U

def gridFaces (c : X.cell (p+1+1)) :=
  Finset.univ.filter fun a : X.cell (p+1) => IsFace (G.coord _ a).val (G.coord _ c).val

omit [NeZero L] in
theorem gridFaces_card (hi : Function.Injective (G.coord (p+1))) (c : X.cell (p+1+1)) :
    (gridFaces G c).card ≤ 2 * (p+1+1).toNat := by
  let j : Site D L (p+1) 1 := .inl (0,G.coord _ c)
  let f : X.cell (p+1) → Site D L (p+1) 1 := fun a => .inr (0,G.coord _ a)
  have he : Function.Injective f := by
    intro x y h
    exact hi (congrArg Prod.snd (Sum.inr.inj h))
  have sub : (gridFaces G c).image f ⊆ facets j := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,u,hu⟩ := facet_form _ _ (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨(i,u), Finset.mem_univ _,
      congrArg Sum.inr (Prod.ext rfl (Subtype.ext hu.symm))⟩
  rw [← Finset.card_image_of_injective _ he]
  exact (Finset.card_le_card sub).trans (facets_card j)

theorem split_card (hg : ∀ q, Function.Bijective (G.coord q)) :
    (∑ a, (verticals G U a).card) + (horizontals G U).card = U.card := by
  let e (q) := Equiv.ofBijective _ (hg q)
  let h := Equiv.prodCongr (Equiv.refl (ZMod m)) (e (p+1+1))
  let v := Equiv.prodCongr (Equiv.refl (ZMod m)) (e (p+1))
  let f := fun j : Site D L (p+1) m => if j ∈ U then (1 : ℕ) else 0
  have he : ∑ j, f j = U.card := by
    have hu : Finset.univ.filter (fun j => j ∈ U) = U := by ext; simp
    simp only [f, Finset.sum_boole, hu, Nat.cast_id]
  rw [← he, Fintype.sum_sum_type, ← Equiv.sum_comp h, ← Equiv.sum_comp v,
    Fintype.sum_prod_type (fun j => f (.inr (v j))), Finset.sum_comm, add_comm]
  simp only [f, v, h, Equiv.prodCongr_apply, Prod.map, Nat.cast_id, Equiv.refl_apply, e,
    Equiv.ofBijective_apply, Finset.sum_boole, horizontals, verticals]

variable (hM : m ≤ M) (d : Bool)

def occupied (hM : m ≤ M) (d : Bool) (x : Spacetime.Col X (p+1) M) :=
  sites (retained (G.history (TimeBlocks.balanced M m hM) d x))

variable {x : Spacetime.Col X (p+1) M}

theorem horizontal_support (hg : ∀ q, Function.Bijective (G.coord q))
    (hx : occupied G hM d x = U) : HorizontalOn (horizontals G U) x := by
  intro b c
  rw [horizontals, Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← hx, occupied,
    mem_sites, retained_ne, Grid.history_ne]
  rw [and_iff_left (show Keep (G.history (TimeBlocks.balanced M m hM) d x)
    (.inl (b,G.coord _ c)) from Or.inl trivial)]
  constructor
  · rintro ⟨⟨i,c'⟩|⟨i,a⟩,hne,he⟩
    · obtain ⟨hb,hc⟩ := Prod.mk.inj (Sum.inl.inj he)
      have := (hg _).1 hc
      subst c'
      exact ⟨i,(slices_owner hM i b).mpr hb,hne⟩
    · simp [Grid.address] at he
  · rintro ⟨i,hi,hne⟩
    exact ⟨.inl (i,c),hne,congrArg Sum.inl (Prod.ext ((slices_owner hM i b).mp hi) rfl)⟩

theorem vertical_support (hg : ∀ q, Function.Bijective (G.coord q))
    (hx : occupied G hM d x = U) : VerticalOn (horizontals G U) (gridFaces G)
      (verticals G U) d x := by
  intro a b
  let T := TimeBlocks.balanced M m hM
  let z := G.history T d x
  let r : Site D L (p+1) m := .inr (b,G.coord _ a)
  have he : z r ≠ 0 ↔ ∃ i ∈ slices M b, column d x a i ≠ 0 := by
    rw [show z = G.history T d x from rfl, Grid.history_ne]
    constructor
    · rintro ⟨⟨i,c⟩|⟨i,a'⟩,hne,he⟩
      · simp [Grid.address,r] at he
      · obtain ⟨hb,ha⟩ := Prod.mk.inj (Sum.inr.inj he)
        have := (hg _).1 ha
        subst a'
        exact ⟨_,(slices_owner hM _ b).mpr hb, by rwa [read_column]⟩
    · rintro ⟨i,hi,hne⟩
      have hh : slabIndex d (if d then i-1 else i) = i := by cases d <;> simp [slabIndex]
      exact ⟨.inr (if d then i-1 else i,a),hne,congrArg Sum.inr
        (Prod.ext ((congrArg T.owner hh).trans ((slices_owner hM i b).mp hi)) rfl)⟩
  have hk : Keep z r ↔ b ∉ touched (horizontals G U) (gridFaces G) a := by
    have hu (j) : j ∈ U ↔ retained z j ≠ 0 := by rw [← hx,occupied,mem_sites]
    constructor
    · intro h ht
      obtain ⟨j,hb,ha⟩ := (Finset.mem_filter.mp ht).2
      have hn := (retained_ne.mp ((hu _).mp (Finset.mem_filter.mp j.property).2)).1
      exact (h.resolve_left (by simp [r,horizontal]))
        ⟨.inl (j.val.1,G.coord _ j.val.2),hn,trivial,hb.symm,(Finset.mem_filter.mp ha).2⟩
    · intro h
      right
      rintro ⟨⟨i,c⟩|⟨i,a'⟩,hn,hh,hc⟩
      · obtain ⟨y,rfl⟩ := (hg _).2 c
        have hj : (i,y) ∈ horizontals G U :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hu _).mpr (retained_ne.mpr ⟨hn,.inl hh⟩)⟩
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(i,y),hj⟩,hc.1.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.2⟩⟩)
      · exact hh.elim
  rw [verticals, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  conv_lhs => rw [← hx, occupied, mem_sites, retained_ne]
  exact (and_comm.trans (and_congr hk he))

end
end PolymerGas.Activity
