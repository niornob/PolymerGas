import PolymerGas.Cubical.Signs

/-! Orientation of a permutation restricted to the active axes.
Deleting one axis removes just the inversions involving that axis. -/
namespace PolymerGas.Cubical
noncomputable section
variable {d : ℕ} (R : Type) [CommRing R] (σ : Equiv.Perm (Fin d))

def inversion (i j : Fin d) : R :=
  if i < j ∧ σ j < σ i then -1 else 1

def axisSign (S : Finset (Fin d)) : R := ∏ i ∈ S, ∏ j ∈ S, inversion R σ i j

theorem axisSign_sq (S : Finset (Fin d)) :
    axisSign R σ S * axisSign R σ S = 1 := by
  unfold axisSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  unfold inversion
  split <;> simp

theorem inversion_pair (i j : Fin d) :
    inversion R σ i j * inversion R σ j i =
      (if j < i then (-1:R) else 1) * (if σ j < σ i then -1 else 1) := by
  unfold inversion
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h <;>
      simp [hij, not_lt.mpr hij.le, h, not_lt.mpr h.le]
  · subst j
    simp
  · rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h <;>
      simp [hij, not_lt.mpr hij.le, h, not_lt.mpr h.le]

theorem coeff_prod {S : Finset (Fin d)} {i : Fin d} (hi : i ∈ S) :
    coeff R S i = ∏ j ∈ S, if j < i then (-1:R) else 1 := by
  rw [← Finset.prod_filter, Finset.prod_const, coeff, if_pos hi]

theorem axisSign_erase (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    axisSign R σ S = axisSign R σ (S.erase i) *
      (coeff R S i * coeff R (S.map σ.toEmbedding) (σ i)) := by
  have hm : σ i ∈ S.map σ.toEmbedding := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  rw [coeff_prod R hi, coeff_prod R hm, Finset.prod_map, ← Finset.prod_mul_distrib]
  have h : ∀ j, (if j < i then (-1:R) else 1) *
      (if σ.toEmbedding j < σ i then -1 else 1) = inversion R σ i j * inversion R σ j i :=
    fun j => (inversion_pair R σ i j).symm
  simp_rw [h]
  unfold axisSign
  rw [← Finset.prod_erase_mul _ _ hi, Finset.prod_mul_distrib]
  have he : (∏ j ∈ S, inversion R σ j i) = ∏ j ∈ S.erase i, inversion R σ j i := by
    rw [← Finset.prod_erase_mul _ _ hi]
    simp [inversion]
  rw [he, mul_comm (∏ j ∈ S, inversion R σ i j), ← mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [Finset.prod_erase_mul _ _ hi]

theorem coeff_permute (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    coeff R (S.map σ.toEmbedding) (σ i) =
      axisSign R σ (S.erase i) * axisSign R σ S * coeff R S i := by
  have hc : coeff R S i * coeff R S i = 1 := by
    rw [coeff_prod R hi, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    split <;> simp
  rw [axisSign_erase R σ S i hi, ← mul_assoc, axisSign_sq, one_mul,
    mul_right_comm, hc, one_mul]

end
end PolymerGas.Cubical
