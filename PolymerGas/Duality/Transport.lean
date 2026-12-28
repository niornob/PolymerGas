import PolymerGas.Duality.Raw

/-! Express the transformed sum on a second cellular complex. Only the two
paired degrees and the transpose relation between them are needed. -/

namespace PolymerGas.Duality
open Gas Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)}
    {p s : ℤ} (e : X.cell p ≃ Y.cell (s+1)) (f : X.cell (p+1) ≃ Y.cell s)
    (ht : ∀ i j, X.bd p i j = Y.bd s (f j) (e i))

omit [NeZero N] in
include ht in
theorem transport_d (y : Y.Col s) (i : X.cell p) :
    X.boundary p (y ∘ f) i = Y.d s y (e i) := by
  rw [Cellular.boundary_apply, Cellular.d_apply]
  exact Fintype.sum_equiv f _ _ fun j => by rw [ht]; rfl

include ht in
theorem transport_raw
    (W : X.cell (p+1) → ZMod N → ℂ) (V : X.cell p → ZMod N → ℂ)
    (q : Y.Col s) (r : X.Col p) :
    partition (X.d p) W V (q ∘ f) r / scale N (X.cell p) =
      partition (Y.d s) (reflected V ∘ e.symm) (forward W ∘ f.symm)
        (r ∘ e.symm) q / scale N (X.cell (p+1)) := by
  rw [raw (X.d p) (X.boundary p) W V _ _ (X.stokes p)]
  congr 1
  symm
  let E : Y.Col s ≃ X.Col (p+1) := Equiv.arrowCongr f.symm (Equiv.refl (ZMod N))
  apply Fintype.sum_equiv E
  intro y
  have he : E y = y ∘ f := rfl
  have hd : y ⬝ᵥ q = E y ⬝ᵥ (q ∘ f) := by
    exact (Fintype.sum_equiv f _ _ fun _ => rfl).symm
  rw [he] at hd
  rw [he, hd]
  congr 1
  · congr 1
    symm
    apply Fintype.prod_equiv e
    intro i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.add_apply, transport_d e f ht]
  · symm
    apply Fintype.prod_equiv f
    intro j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end PolymerGas.Duality
