import PolymerGas.Geometry.Time

namespace PolymerGas.Spacetime

variable {R : Type} [CommRing R] {M : ℕ} [NeZero M]

theorem endpoint_sum (k : ℕ) (n : ZMod M) (f : ZMod M → R) :
    (∑ i, timeEndpointCoeff k i n * f i) =
      (-1 : R)^k * (f (n - 1) - f n) := by
  simp only [timeEndpointCoeff, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib,
    show ∀ i : ZMod M, i + 1 = n ↔ i = n - 1 from fun i => eq_sub_iff_add_eq.symm]
  simp

theorem sum_back (f : ZMod M → R) :
    ∑ i, (f (i - 1) - f i) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ i : ZMod M, f (i - 1)) = ∑ i : ZMod M, f i := by
    exact Fintype.sum_equiv (Equiv.addRight (-1)) _ _ (by
      intro i
      simp [Equiv.addRight, sub_eq_add_neg])
  rw [h]
  exact sub_self _

end PolymerGas.Spacetime
