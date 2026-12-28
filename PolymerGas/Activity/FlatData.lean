import PolymerGas.Activity.FlatSlices

/-! Initial cocycle and slab labels are independent except for the sum constraint. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero M] (X : Cellular (ZMod N)) (p : ℤ)

abbrev Slabs (M : ℕ) [NeZero M] := {n : ZMod M → X.Col p // X.d p (∑ i, n i) = 0}

def initialData (φ : LinearMap.ker ((product X M).d p)) :
    LinearMap.ker (X.d (p+1)) × Slabs X p M := by
  let z := (assemble X p M).symm φ.val
  have he : (product X M).d p (assemble X p M (z.1,z.2)) = 0 := by
    rw [Prod.mk.eta,Equiv.apply_symm_apply]
    exact φ.property
  exact (⟨z.1 0,((flat_iff X p z.1 z.2).mp he).1 0⟩,⟨z.2,slab_closed X p z.1 z.2 he⟩)

def flatData (M : ℕ) [NeZero M] :
    LinearMap.ker ((product X M).d p) ≃ LinearMap.ker (X.d (p+1)) × Slabs X p M where
  toFun := initialData X p
  invFun a := ⟨assemble X p M (evolve X p a.2.val a.1.val,a.2.val),
    evolve_flat X p a.2.val a.1.val a.1.property a.2.property⟩
  left_inv φ := by
    let z := (assemble X p M).symm φ.val
    have he : (product X M).d p (assemble X p M (z.1,z.2)) = 0 := by
      rw [Prod.mk.eta,Equiv.apply_symm_apply]
      exact φ.property
    apply Subtype.ext
    change assemble X p M (evolve X p z.2 (z.1 0),z.2) = φ.val
    rw [evolve_unique X p z.1 z.2 he,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv a := by
    apply Prod.ext
    · exact Subtype.ext (evolve_zero X p a.2.val a.1.val)
    · exact Subtype.ext rfl

theorem flat_data_count (M : ℕ) [NeZero M] :
    Nat.card (LinearMap.ker ((product X M).d p)) =
      Nat.card (LinearMap.ker (X.d (p+1))) * Nat.card (Slabs X p M) := by
  rw [Nat.card_congr (flatData X p M), Nat.card_prod]

end
end PolymerGas.Activity
