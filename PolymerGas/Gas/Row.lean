import PolymerGas.Geometry.Dual

namespace PolymerGas.Gas

theorem restrict_row {I : Type} [Fintype I] {R : Type} [CommRing R]
    (a x : I → R) (p : I → Prop) [DecidablePred p]
    (h : ∑ i, a i * x i = 0)
    (hp : ∀ i j, a i ≠ 0 → a j ≠ 0 → x i ≠ 0 → x j ≠ 0 → p i → p j) :
    (∑ i, a i * (if p i then x i else 0)) = 0 := by
  by_cases hex : ∃ i, a i ≠ 0 ∧ x i ≠ 0 ∧ p i
  · obtain ⟨i, hai, hxi, hpi⟩ := hex
    have hall : ∀ j, p j ∨ a j * x j = 0 := by
      intro j
      by_cases haj : a j = 0
      · right
        simp [haj]
      · by_cases hxj : x j = 0
        · right
          simp [hxj]
        · left
          exact hp i j hai haj hxi hxj hpi
    calc
      (∑ j, a j * (if p j then x j else 0)) = ∑ j, a j * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        rcases hall j with hpj | hzero
        · simp [hpj]
        · by_cases hpj : p j
          · simp [hpj]
          · simp [hpj, hzero]
      _ = 0 := h
  · have hall : ∀ j, a j * (if p j then x j else 0) = 0 := by
      intro j
      by_cases hpj : p j
      · by_cases haj : a j = 0
        · simp [haj]
        · by_cases hxj : x j = 0
          · simp [hxj]
          · exfalso
            exact hex ⟨j, haj, hxj, hpj⟩
      · simp [hpj]
    calc
      (∑ j, a j * (if p j then x j else 0)) = ∑ j, 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hall j
      _ = 0 := by simp

end PolymerGas.Gas
