import PolymerGas.Point.SquareGraph

namespace PolymerGas.Point
open Gas Cubical

theorem tile_meet_eq {L : ℕ} (a b : Tile 2 L)
    (h : (spatialGraph 2 L).meet (.inr (.inr a)) (.inr (.inr b))) : a = b := by
  obtain ⟨t, ha, hb⟩ := h
  rcases t with t | w
  · rcases t with v | e | c
    · exact False.elim ha
    · exact False.elim ha
    · exact ha.symm.trans hb
  · have face_partner_eq {c : Tile 2 L} (hf : IsFace w (partner c.val)) :
        w = partner c.val := by
      have hzero : (partner c.val).2 = ∅ := by
        change (c.val.2ᶜ) = ∅
        apply Finset.card_eq_zero.mp
        have hc : c.val.2.card = 2 := by exact_mod_cast c.property
        have hsum : c.val.2.card + (c.val.2ᶜ).card = 2 := by simp [Finset.card_add_card_compl]
        omega
      apply Prod.ext
      · funext j
        have hj := hf.2 j
        simpa [hzero] using hj.resolve_right (by simp [hzero])
      · apply Finset.Subset.antisymm hf.1
        simp [hzero]
    apply Subtype.ext
    have hp : partner a.val = partner b.val := (face_partner_eq (c := a) ha).symm.trans
      (face_partner_eq (c := b) hb)
    have := congrArg inversePartner hp
    simpa [inverse_partner] using this

end PolymerGas.Point
