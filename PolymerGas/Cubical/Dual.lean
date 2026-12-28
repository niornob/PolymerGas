import PolymerGas.Cubical.Boundary
import PolymerGas.Cubical.Complement
import PolymerGas.Cubical.Pairing

/-! The dual cell orientations absorb the order of the complementary
directions and the reversal of the two endpoints. -/

namespace PolymerGas.Cubical

variable {d L : ℕ} (R : Type) [CommRing R]

def orientation (S : Finset (Fin d)) : R := ∏ i ∈ S, (-1 : R)^(i.val + 1)

theorem orientation_square (S : Finset (Fin d)) :
    orientation R S * orientation R S = 1 := by
  unfold orientation
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem orientation_erase (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    orientation R (S.erase i) * orientation R S = (-1 : R)^(i.val + 1) := by
  have he : orientation R (S.erase i) * (-1 : R)^(i.val + 1) = orientation R S :=
    Finset.prod_erase_mul _ _ hi
  rw [← he, ← mul_assoc, orientation_square, one_mul]

theorem dual_sign (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S) :
    orientation R Sᶜ * orientation R (S.erase i)ᶜ * coeff R (S.erase i)ᶜ i =
      -coeff R S i := by
  have hm : i ∈ (S.erase i)ᶜ := by simp
  have h := orientation_erase R (S.erase i)ᶜ i hm
  rw [compl_erase S i hi] at h
  rw [h, coeff, coeff, if_pos hi, if_pos hm, pow_succ, ← prefix_compl S i, pow_add]
  generalize (-1 : R) ^ (S.filter (fun j => j < i)).card = a
  generalize ((S.erase i)ᶜ.filter (fun j => j < i)).card = b
  rw [mul_right_comm _ (-1 : R), mul_assoc a, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    mul_one, mul_neg_one]

/-- Change the chosen orientation of each cell on the periodic dual grid. -/
def dualEntry (a c : Cube d L) : R :=
  orientation R a.2 * orientation R c.2 * entry R a c

private theorem dual_term (a c : Cube d L) (i : Fin d) (t : ZMod L) :
    orientation R (partner c).2 * orientation R (partner a).2 *
      (coeff R (partner a).2 i * (if face (partner a) i (1-t) = partner c then 1 else 0)) =
    -(coeff R c.2 i * (if face c i t = a then 1 else 0)) := by
  by_cases h : i ∈ c.2 ∧ face c i t = a
  · have hd := (face_duality c a i t).mp h
    rw [if_pos hd.2, if_pos h.2, mul_one, mul_one, ← h.2]
    exact dual_sign R c.2 i h.1
  · have hd := mt (face_duality c a i t).mpr h
    have hz : coeff R c.2 i * (if face c i t = a then 1 else 0) = 0 := by
      by_cases hi : i ∈ c.2
      · rw [if_neg (fun he => h ⟨hi, he⟩), mul_zero]
      · simp [coeff, hi]
    rw [hz, neg_zero]
    by_cases hi : i ∈ (partner a).2
    · rw [if_neg (fun he => hd ⟨hi, he⟩), mul_zero, mul_zero]
    · simp [coeff, hi]

theorem dual_incidence (a c : Cube d L) :
    dualEntry R (partner c) (partner a) = entry R a c := by
  unfold dualEntry entry diff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₀ := dual_term R a c i 0
  have h₁ := dual_term R a c i 1
  rw [sub_zero] at h₀
  rw [sub_self] at h₁
  rw [mul_sub, mul_sub, h₀, h₁, neg_sub_neg, mul_sub]

def dual (d L : ℕ) [NeZero L] : Dual (torus R d L) where
  cell p := Cell d L (d-p)
  θ p := (pairing d L p).symm
  bd _ := Matrix.of fun a c => dualEntry R a.val c.val
  incidence p a b := by
    change dualEntry R a.val b.val =
      entry R (inversePartner b.val) (inversePartner a.val)
    rw [← dual_incidence, partner_inverse, partner_inverse]

end PolymerGas.Cubical
