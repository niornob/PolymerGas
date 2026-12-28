import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

namespace PolymerGas.Gas

open scoped Classical

theorem enumeration_card {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (s : Finset α) (h : s.card = n) :
    Fintype.card {v : Fin n → α // Function.Injective v ∧ Finset.univ.image v = s} = Nat.factorial n := by
  let e : Fin n ≃ ↥s := Fintype.equivOfCardEq (by simpa using h.symm)
  let toPerm (v : {v : Fin n → α // Function.Injective v ∧ Finset.univ.image v = s}) : Fin n ≃ ↥s :=
    Equiv.ofBijective
      (fun i => (⟨v.val i, by
        have hx := Finset.mem_image_of_mem v.val (Finset.mem_univ i)
        rw [v.property.2] at hx
        exact hx⟩ : ↥s))
      ⟨by
        intro i j hij
        apply v.property.1
        exact congrArg Subtype.val hij,
       by
        intro a
        have ha : a.val ∈ Finset.univ.image v.val := by rw [v.property.2]; exact a.property
        rcases Finset.mem_image.mp ha with ⟨i, _, hi⟩
        exact ⟨i, Subtype.ext hi⟩⟩
  have hcard : Fintype.card {v : Fin n → α // Function.Injective v ∧ Finset.univ.image v = s} =
      Fintype.card (Fin n ≃ ↥s) := by
    apply Fintype.card_congr
    refine Equiv.ofBijective toPerm ?_
    constructor
    · intro v w hvw
      apply Subtype.ext
      funext i
      exact congrArg (fun u : Fin n ≃ ↥s => (u i).val) hvw
    · intro f
      let v : Fin n → α := fun i => (f i).val
      have hinj : Function.Injective v := by
        intro i j hij
        have : f i = f j := Subtype.ext hij
        exact f.injective this
      have himage : Finset.univ.image v = s := by
        apply Finset.ext
        intro a
        constructor
        · intro ha
          rcases Finset.mem_image.mp ha with ⟨i, _, hi⟩
          rw [← hi]
          exact (f i).property
        · intro ha
          obtain ⟨i, hi⟩ := f.surjective ⟨a, ha⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
      refine ⟨⟨v, hinj, himage⟩, ?_⟩
      exact Equiv.ext fun _ => Subtype.ext rfl
  calc
    _ = Fintype.card (Fin n ≃ ↥s) := hcard
    _ = Fintype.card (Fin n ≃ Fin n) := by
      exact Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) e.symm)
    _ = Nat.factorial n := by simp [Fintype.card_perm]

end PolymerGas.Gas
