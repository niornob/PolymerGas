import PolymerGas.Duality.Normalization

namespace PolymerGas.Activity

open scoped BigOperators
open Classical

noncomputable section

theorem slab_count {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [Finite A]
    [AddCommGroup B] [Module R B] [Finite B] (F : A →ₗ[R] B) (M : ℕ) [NeZero M] :
    Nat.card {n : ZMod M → A // F (∑ i, n i) = 0} * Nat.card (LinearMap.range F) =
      Nat.card (ZMod M → A) := by
  let total : (ZMod M → A) →ₗ[R] A :=
    { toFun := fun n => ∑ i, n i
      map_add' := by intro n m; simp [Finset.sum_add_distrib]
      map_smul' := by intro r n; simp [Finset.smul_sum] }
  let G := F.comp total
  have hcard : Nat.card (ZMod M → A) = Nat.card (LinearMap.ker G) * Nat.card (LinearMap.range G) := by
    have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker G)
    rw [Nat.card_congr (LinearMap.quotKerEquivRange G).toEquiv] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have hker : Nat.card {n : ZMod M → A // F (∑ i, n i) = 0} = Nat.card (LinearMap.ker G) := by
    change Nat.card {n : ZMod M → A // G n = 0} = Nat.card (LinearMap.ker G)
    rfl
  have hrangeSub : LinearMap.range G = LinearMap.range F := by
    apply Submodule.ext
    intro b
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨total n, hn⟩
    · rintro ⟨a, ha⟩
      refine ⟨fun i => if i = 0 then a else 0, ?_⟩
      simp [G, total, ha]
  have hrange : Nat.card (LinearMap.range G) = Nat.card (LinearMap.range F) := by
    rw [hrangeSub]
  rw [hker, ← hrange]
  exact hcard.symm

end
end PolymerGas.Activity
