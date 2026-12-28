import PolymerGas.Cubical.Prism
import PolymerGas.Geometry.Product

/-! The coordinate torus agrees with the product used for the spacetime
weights, with the time factor last and the degree shifted by one. -/

namespace PolymerGas.Cubical
noncomputable section

variable (R : Type) [CommRing R] (d L : ℕ) [NeZero L] (p : ℤ)

def stack : Spacetime.Cell (torus R d L) p L → Cell (d+1) L (p+1)
  | .inl (n,b) => ⟨prism b.val n false, by
      change ((axes b.val.2 false).card : ℤ) = p+1
      simp [axes_card, b.property]⟩
  | .inr (n,a) => ⟨prism a.val n true, by
      change ((axes a.val.2 true).card : ℤ) = p+1
      simp [axes_card, a.property]⟩

theorem stack_bijective : Function.Bijective (stack R d L p) := by
  constructor
  · rintro (⟨m,a⟩ | ⟨m,a⟩) (⟨n,b⟩ | ⟨n,b⟩) he <;>
      simp only [stack, Subtype.mk.injEq, prism_eq] at he
    · exact congrArg Sum.inl (Prod.ext he.2.1 (Subtype.ext he.1))
    · cases he.2.2
    · cases he.2.2
    · exact congrArg Sum.inr (Prod.ext he.2.1 (Subtype.ext he.1))
  · intro c
    let a := project c.val
    let n := c.val.1 (Fin.last d)
    have h := prism_project c.val
    cases hv : decide (Fin.last d ∈ c.val.2) with
    | false =>
      rw [hv] at h
      have ha : (a.2.card : ℤ) = p+1 := by
        have hc := c.property
        rw [← h] at hc
        simpa [prism, axes_card, a] using hc
      exact ⟨.inl (n, ⟨a, ha⟩), Subtype.ext h⟩
    | true =>
      rw [hv] at h
      have ha : (a.2.card : ℤ) = p := by
        have hc := c.property
        rw [← h] at hc
        simpa [prism, axes_card, a] using hc
      exact ⟨.inr (n, ⟨a, ha⟩), Subtype.ext h⟩

def stackEquiv : Spacetime.Cell (torus R d L) p L ≃ Cell (d+1) L (p+1) :=
  Equiv.ofBijective _ (stack_bijective R d L p)

theorem product_diff (f : Cube (d+1) L → R)
    (c : Spacetime.Cell (torus R d L) (p+1) L) :
    (Spacetime.product (torus R d L) L).d p
      (fun a => f (stack R d L p a).val) c = diff f (stack R d L (p+1) c).val := by
  rw [Spacetime.product_d]
  rcases c with ⟨n,b⟩ | ⟨n,b⟩
  · rw [Spacetime.D_horizontal]
    change _ = diff f (prism b.val n false)
    rw [diff_horizontal]
    exact torus_d R (p+1) (fun a => f (prism a n false)) b
  · rw [Spacetime.D_vertical]
    change _ = diff f (prism b.val n true)
    have hb : (p+1).natAbs = b.val.2.card := by
      simpa using congrArg Int.natAbs b.property.symm
    rw [diff_vertical, hb]
    exact congrArg (· + _) (torus_d R p (fun a => f (prism a n true)) b)

theorem product_entry (a : Spacetime.Cell (torus R d L) p L)
    (c : Spacetime.Cell (torus R d L) (p+1) L) :
    (Spacetime.product (torus R d L) L).bd p a c =
      (torus R (d+1) L).bd (p+1) (stackEquiv R d L p a) (stackEquiv R d L (p+1) c) := by
  classical
  change _ = entry R (stack R d L p a).val (stack R d L (p+1) c).val
  unfold entry
  rw [← product_diff, Cellular.d_apply]
  simp [Subtype.val_inj, (stack_bijective R d L p).injective.eq_iff]
  erw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [h]
  · simp

end
end PolymerGas.Cubical
