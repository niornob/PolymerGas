import PolymerGas.Point.DoubleBudget

/-! Regroup the exact sum by its two center arrays and the active links. Both gradients vanish on inactive links. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (m : X.Col ((0:ℤ)+1+1))

theorem double_grouped_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      doubleFactor X β J K =
    ∑ l, ∑ E, ∑ m, doubleGrouped X β J K g f l E m M := by
  rw [normalized_double_trace]
  unfold doubleGrouped
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (X.Col ((0:ℤ)+1+1))))
    (t := (Finset.univ : Finset (ZMod M → Layer X)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (X.cell ((0:ℤ)+1)))))
    (t := (Finset.univ : Finset (ZMod M → Layer X)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (X.Col 0)))
    (t := (Finset.univ : Finset (ZMod M → Layer X)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (X.Col ((0:ℤ)+1+1))))
    (t := (Finset.univ : Finset (FacePowers X M)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (X.cell ((0:ℤ)+1)))))
    (t := (Finset.univ : Finset (FacePowers X M)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (X.Col 0)))
    (t := (Finset.univ : Finset (FacePowers X M)))]
  exact Finset.sum_congr rfl fun v _ => by simp [doubleFixed,ite_and]

theorem inactive_gradients (M : ℕ) [NeZero M]
    (h : doubleGrouped X β J K g f l E m M ≠ 0)
    (b : X.cell ((0:ℤ)+1)) (hb : b ∉ E) :
    X.d 0 l b = 0 ∧ X.boundary (0+1) m b = 0 := by
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  apply if_neg
  rintro ⟨rfl,rfl,rfl,hx,hν⟩
  apply hn
  rw [← hx,← hν]
  exact outside_active X u hb

end
end PolymerGas.Point
