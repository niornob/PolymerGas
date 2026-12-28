import PolymerGas.Point.Uniform
import PolymerGas.Gas.RootWeight

/-! With no active edges the remaining marks can be counted as ordinary connected scalar labels. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {r : TorusSite D L} {x y : TorusField N D L}

def scalarLabel (x : TorusField N D L) (i : TorusSite D L) : ZMod N := (x i).2.1

theorem scalar_live (hx : AtRoot r x) (he : linkCount x = 0) (i : TorusSite D L) :
    scalarLabel x i ≠ 0 ↔ x i ≠ 0 := by
  rcases i with a | b | c
  · exact (profile_live hx.legal (.inl a))
  · simp [scalarLabel,static_edge he]
  · exact (profile_live hx.legal (.inr (.inr c)))

theorem scalar_path (hx : AtRoot r x) (he : linkCount x = 0) {i j : TorusSite D L}
    (h : (spatialGraph D L).Reach x i j) : (spatialGraph D L).Reach (scalarLabel x) i j := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨(scalar_live hx he _).mpr e.1,
      (scalar_live hx he _).mpr e.2.1,e.2.2⟩

def scalarPolymer (x : TorusField N D L) (hx : AtRoot r x) (he : linkCount x = 0) :
    (spatialGraph D L).Polymer (0 : Matrix Empty (TorusSite D L) (ZMod N)) :=
  ⟨scalarLabel x,(by funext i; exact nomatch i),
    fun h => (scalar_live hx he _).mpr hx.here (congrFun h r),
    fun i j hi hj => scalar_path hx he (hx.connected i j ((scalar_live hx he i).mp hi)
      ((scalar_live hx he j).mp hj))⟩

theorem scalar_size (hx : AtRoot r x) (he : linkCount x = 0) (hv : vertexCount x = 0) :
    (Contact.occupied (scalarPolymer x hx he)).card = tileCount x := by
  have hh : Contact.occupied (scalarPolymer x hx he) = footprint (profileOf x) := by
    ext i
    rw [Contact.mem_occupied,mem_footprint,profile_live hx.legal]
    exact scalar_live hx he i
  rw [hh,footprint_card (read_root hx),hv,he,zero_add,zero_add]

theorem tile_positive (hx : AtRoot r x) (he : linkCount x = 0) (hv : vertexCount x = 0) :
    1 ≤ tileCount x := by
  rw [← scalar_size hx he hv]
  exact Finset.card_pos.mpr ⟨r,(Contact.mem_occupied _ _).mpr ((scalar_live hx he r).mpr hx.here)⟩

theorem face_only_card [NeZero N] {Δ n : ℕ} (hd : (spatialGraph D L).DegreeLE Δ)
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, AtRoot r x)
    (he : ∀ x ∈ S, linkCount x = 0) (hv : ∀ x ∈ S, vertexCount x = 0)
    (hn : ∀ x ∈ S, tileCount x = n) :
    (S.card : ℝ) ≤ Contact.growth N Δ ^ n := by
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    have hp := tile_positive (hS z hz) (he z hz) (hv z hz)
    rw [hn z hz] at hp
    let w := fun a : S => scalarPolymer a.val (hS a.val a.property) (he a.val a.property)
    have hi : Function.Injective w := by
      intro a b hab
      apply Subtype.ext
      refine static_unique (hS _ a.property) (hS _ b.property) (he _ a.property) (he _ b.property)
        ((vertex_empty (hv _ a.property)).trans (vertex_empty (hv _ b.property)).symm) ?_
      funext c
      exact congrArg (fun t => t.val (.inr (.inr c))) hab
    have hc := Contact.rooted_polymer_count hd r n hp (S.attach.image w) (by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(scalar_live (hS _ i.property) (he _ i.property) _).mpr (hS _ i.property).here,
        (scalar_size (hS _ i.property) (he _ i.property) (hv _ i.property)).trans (hn _ i.property)⟩)
    rwa [Finset.card_image_of_injective _ hi,Finset.card_attach] at hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    exact pow_nonneg (Contact.growth_nonneg _ _) _

end
end PolymerGas.Point
