import PolymerGas.Point.RootCount

namespace PolymerGas.Point

open scoped Classical

theorem lift_card {I J : Type} (π : I → J) (P : I → Prop) (s : Finset J)
    (h : ∀ j ∈ s, ∃ i, P i ∧ π i = j) :
    ∃ t : Finset I, t.card = s.card ∧ ∀ i ∈ t, P i := by
  classical
  let f : {j // j ∈ s} → I := fun j => Classical.choose (h j.val j.property)
  have hfP : ∀ j, P (f j) := by
    intro j
    exact (Classical.choose_spec (h j.val j.property)).1
  have hfπ : ∀ j, π (f j) = j.val := by
    intro j
    exact (Classical.choose_spec (h j.val j.property)).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have := congrArg π hab
    rw [hfπ a, hfπ b] at this
    exact this
  refine ⟨s.attach.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hfP j

end PolymerGas.Point
