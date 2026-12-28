import PolymerGas.Point.ActiveRoots
import PolymerGas.Cubical.Vertices

/-! With no active edges, all vertices have the same label. If that label is nonzero there are no occupied faces. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {r : TorusSite D L} {x y : TorusField N D L}

theorem static_edge (he : linkCount x = 0) (b : Link D L) : x (.inr (.inl b)) = 0 := by
  by_contra hn
  have hb : b ∈ (profileOf x).links := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  exact (Finset.card_pos.mpr ⟨b,hb⟩).ne' he

theorem static_powers (he : linkCount x = 0) : powersOf (torus (ZMod N) D L) x = 0 := by
  exact Prod.ext (funext fun b => congrArg (fun m : Mark N => m.2.1) (static_edge he b))
    (funext fun b => congrArg (fun m : Mark N => m.2.2) (static_edge he b))

theorem static_constant (hx : AtRoot r x) (he : linkCount x = 0) :
    ∃ a : ZMod N, ∀ b, (profileOf x).vertex b = a := by
  have hc : (torus (ZMod N) D L).d 0 (profileOf x).vertex = 0 := by
    change (torus (ZMod N) D L).d 0 (labels _ x) = 0
    rw [← hx.legal.shift,static_powers he]
    rfl
  let B : Box D L := fun _ => ⟨0,L-1,by have := NeZero.pos L; omega⟩
  obtain ⟨a,ha⟩ := box_constant B (profileOf x).vertex (fun c _ => congrFun hc c)
  refine ⟨a,fun b => ha b ?_⟩
  intro i
  have hb : b.val.2 = ∅ := Finset.card_eq_zero.mp (by have := b.property; omega)
  rw [hb,if_neg (Finset.notMem_empty _)]
  change (b.val.1 i - 0).val ≤ L - 1
  have := ZMod.val_lt (b.val.1 i - 0)
  omega

theorem static_reach (he : linkCount x = 0) {a : Vtx D L} {i : TorusSite D L}
    (h : (spatialGraph D L).Reach x (.inl a) i) : ∃ w, i = Sum.inl w := by
  induction h with
  | refl => exact ⟨a,rfl⟩
  | @tail j z _ e ih =>
    obtain ⟨w,rfl⟩ := ih
    rcases z with t | b | c
    · exact ⟨t,rfl⟩
    · exact (e.2.1 (static_edge he b)).elim
    · exact (vertex_face w c e.2.2).elim

theorem static_no_faces (hx : AtRoot r x) (he : linkCount x = 0) (hv : vertexCount x ≠ 0) :
    (profileOf x).tile = 0 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv)
  have hn := (profile_live hx.legal (.inl a)).mp (Finset.mem_filter.mp ha).2
  funext c
  by_contra hc
  have ht := (profile_live hx.legal (.inr (.inr c))).mp hc
  obtain ⟨w,hw⟩ := static_reach he (hx.connected _ _ hn ht)
  cases hw

theorem static_unique (hx : AtRoot r x) (hy : AtRoot r y)
    (he : linkCount x = 0) (he' : linkCount y = 0)
    (hv : (profileOf x).vertex = (profileOf y).vertex)
    (hf : (profileOf x).tile = (profileOf y).tile) : x = y := by
  have hs : (profileOf x).links = (profileOf y).links :=
    (Finset.card_eq_zero.mp he).trans (Finset.card_eq_zero.mp he').symm
  rw [← encode_recover _ x hx.legal.shape,← encode_recover _ y hy.legal.shape,
    static_powers he,static_powers he']
  exact congrArg (fun p : Profile N D L =>
    encode (torus (ZMod N) D L) p.vertex p.links p.tile 0)
    (show profileOf x = profileOf y by
      generalize profileOf x = p at *
      generalize profileOf y = q at *
      cases p
      cases q
      simp_all only)

end
end PolymerGas.Point
