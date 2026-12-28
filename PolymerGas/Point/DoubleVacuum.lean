import PolymerGas.Point.DoubleQuiet

/-! The empty profile sums over all neutral center histories and has normalized weight one. -/

namespace PolymerGas.Point
open Gas Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

theorem double_vacuum (M : ℕ) [NeZero M] (hb : 0 ≤ β)
    (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c) :
    doubleGrouped X β J K g f 0 ∅ 0 M = 1 := by
  unfold doubleGrouped
  calc
    _ = ∑ n : X.cell 0 → ZMod M → ZMod N, ∑ v : FacePowers X M,
        quietCenters β J n * quietCenters β K (faceAt X v) := by
      symm
      have hin : Function.Injective (quiet (M := M) X) := by
        intro n m he
        exact congrArg (starAt X) he
      refine Fintype.sum_of_injective _ hin _ _ ?_ ?_
      · intro u hu
        refine Finset.sum_eq_zero fun v _ => if_neg ?_
        rintro ⟨_,ha,_⟩
        apply hu
        refine ⟨starAt X u,(histories X M).injective (Prod.ext rfl (funext fun b => ?_))⟩
        have he : b ∉ active X u := by simp [ha]
        rw [mem_active,not_not] at he
        change edgeAt X (quiet X (starAt X u)) b = edgeAt X u b
        rw [he]
        funext j
        cases j <;> rfl
      · intro n
        exact Finset.sum_congr rfl fun v _ => (double_quiet X β J K g f n v).symm
    _ = 1 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,quiet_centers_sum β J hb hj,one_mul]
      exact ((faceHistories X M).sum_comp (quietCenters β K)).trans
        (quiet_centers_sum β K hb hk)

end
end PolymerGas.Point
