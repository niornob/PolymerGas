import PolymerGas.Cubical.Cells

/-! The dual base vertex labels the lower corner of the surrounding
primal cube. Complementation changes an active interval into a point. -/

namespace PolymerGas.Cubical

variable {d L : ℕ}

def partner (c : Cube d L) : Cube d L :=
  (fun j => if j ∈ c.2 then c.1 j else c.1 j - 1, c.2ᶜ)

def inversePartner (c : Cube d L) : Cube d L :=
  (fun j => if j ∈ c.2 then c.1 j + 1 else c.1 j, c.2ᶜ)

theorem inverse_partner (c : Cube d L) : inversePartner (partner c) = c := by
  apply Prod.ext
  · funext j
    by_cases h : j ∈ c.2 <;> simp [partner, inversePartner, h]
  · exact compl_compl _

theorem partner_inverse (c : Cube d L) : partner (inversePartner c) = c := by
  apply Prod.ext
  · funext j
    by_cases h : j ∈ c.2 <;> simp [partner, inversePartner, h]
  · exact compl_compl _

theorem compl_degree (S : Finset (Fin d)) :
    ((Sᶜ : Finset (Fin d)).card : ℤ) = d - (S.card : ℤ) := by
  have h := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at h
  omega

def pairing (d L : ℕ) (p : ℤ) : Cell d L p ≃ Cell d L (d-p) where
  toFun c := ⟨partner c.val, by
    change ((c.val.2ᶜ : Finset (Fin d)).card : ℤ) = d-p
    rw [compl_degree, c.property]⟩
  invFun c := ⟨inversePartner c.val, by
    change ((c.val.2ᶜ : Finset (Fin d)).card : ℤ) = p
    rw [compl_degree, c.property]
    omega⟩
  left_inv c := Subtype.ext (inverse_partner c.val)
  right_inv c := Subtype.ext (partner_inverse c.val)

/-- At the dual edge the opposite endpoint selects the primal coface. -/
theorem partner_face (c : Cube d L) (i : Fin d) (hi : i ∈ c.2) (t : ZMod L) :
    face (partner (face c i t)) i (1-t) = partner c := by
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j
      simp [face, partner, hi]
    · simp [face, partner, h]
  · ext j
    by_cases h : j = i
    · subst j
      simp [face, partner, hi]
    · simp [face, partner, h]

theorem face_duality (c a : Cube d L) (i : Fin d) (t : ZMod L) :
    (i ∈ c.2 ∧ face c i t = a) ↔
      (i ∈ (partner a).2 ∧ face (partner a) i (1-t) = partner c) := by
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨by simp [partner, face], partner_face c i hi t⟩
  · rintro ⟨hi, he⟩
    have hc : c = inversePartner (face (partner a) i (1-t)) := by
      rw [he, inverse_partner]
    rw [hc]
    constructor
    · simp [inversePartner, face]
    · apply Prod.ext
      · funext j
        by_cases h : j = i
        · subst j
          have ha : i ∉ a.2 := Finset.mem_compl.mp hi
          simp [face, inversePartner, partner, ha]
        · by_cases hj : j ∈ a.2 <;> simp [face, inversePartner, partner, h, hj]
      · ext j
        by_cases h : j = i
        · subst j
          have ha : i ∉ a.2 := Finset.mem_compl.mp hi
          simp [face, inversePartner, ha]
        · simp [face, inversePartner, partner, h]

end PolymerGas.Cubical
