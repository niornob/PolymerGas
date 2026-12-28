import PolymerGas.Geometry.Dual

namespace PolymerGas.Cubical

variable {d : ℕ} (R : Type) [CommRing R]

def coeff (S : Finset (Fin d)) (i : Fin d) : R :=
  if i ∈ S then (-1 : R) ^ (S.filter (fun j => j < i)).card else 0

private theorem coeff_lt (S : Finset (Fin d)) (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (h : i < j) : coeff R S i * coeff R (S.erase i) j =
      -(coeff R S j * coeff R (S.erase j) i) := by
  have hm : i ∈ S.filter (fun k => k < j) := by simp [hi, h]
  have hn : j ∉ S.filter (fun k => k < i) := by simp [not_lt.mpr h.le]
  have hji := Finset.mem_erase.mpr ⟨h.ne.symm, hj⟩
  have hij := Finset.mem_erase.mpr ⟨h.ne, hi⟩
  simp only [coeff, if_pos hi, if_pos hj, if_pos hji, if_pos hij, Finset.filter_erase,
    Finset.erase_eq_of_notMem hn]
  rw [← Finset.card_erase_add_one hm, pow_succ, mul_neg_one, neg_mul, neg_neg, mul_comm]

theorem coeff_swap (S : Finset (Fin d)) (i j : Fin d) :
    coeff R S i * coeff R (S.erase i) j =
      -(coeff R S j * coeff R (S.erase j) i) := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rcases lt_trichotomy i j with h | h | h
      · exact coeff_lt R S i j hi hj h
      · subst j
        simp [coeff]
      · rw [coeff_lt R S j i hj hi h, neg_neg]
    · simp [coeff, hj]
  · simp [coeff, hi]

end PolymerGas.Cubical
