import PolymerGas.Point.Vacuum
import PolymerGas.Point.DoubleGrouped

/-! When both aggregate center labels vanish and no edge is active, both gradient tests hold automatically. -/

namespace PolymerGas.Point
open Gas Quantum
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)

def quietCenters {I : Type} [Fintype I] (J : I → ℝ) (n : I → ZMod M → ZMod N) :=
  if ∀ a, ∑ i, n a i = 0 then ∏ a, vertexWeight β (J a) (n a) else 0

theorem quiet_centers_sum {I : Type} [Fintype I] [DecidableEq I] (J : I → ℝ)
    (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) :
    (∑ n : I → ZMod M → ZMod N, quietCenters β J n) = 1 := by
  let w := fun a (n : ZMod M → ZMod N) =>
    if ∑ i, n i = 0 then vertexWeight β (J a) n else 0
  calc
    _ = ∑ n : I → ZMod M → ZMod N, ∏ a, w a (n a) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold quietCenters
      split
      · next h => exact Finset.prod_congr rfl fun a _ => (if_pos (h a)).symm
      · next h =>
          obtain ⟨a,ha⟩ := not_forall.mp h
          exact (Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)).symm
    _ = 1 := by
      rw [← Fintype.prod_sum w]
      exact Finset.prod_eq_one fun a _ => quiet_star β M (J a) hb (hj a)

theorem double_quiet (n : X.cell 0 → ZMod M → ZMod N) (v : FacePowers X M) :
    doubleFixed X β J K g f 0 ∅ 0 (quiet X n) v =
      quietCenters β J n * quietCenters β K (faceAt X v) := by
  have he (b) : edgeAt X (quiet X n) b = emptyHistory (Slots M) N := by
    funext j
    cases j <;> rfl
  have ha : active X (quiet X n) = ∅ := by ext b; rw [mem_active,he]; simp
  have hc : charge X (quiet X n) = 0 ↔ ∀ a, ∑ i, n a i = 0 := by
    rw [funext_iff]
    simp only [charge_at]
    rfl
  have hf : faceCharge X v = 0 ↔ ∀ c, ∑ i, faceAt X v c i = 0 := by
    simp only [funext_iff,faceCharge,Finset.sum_apply,faceAt,Pi.zero_apply]
  have hh (h : charge X (quiet X n) = 0) (k : faceCharge X v = 0) :
      Balanced X (quiet X n) v := by
    have hu (b) := outside_active X (quiet X n) (b := b) (by simp [ha])
    rw [Balanced,h,k,map_zero,map_zero]
    exact ⟨funext fun b => (hu b).1,funext fun b => (hu b).2⟩
  unfold doubleFixed quietCenters
  by_cases h : charge X (quiet X n) = 0
  · by_cases k : faceCharge X v = 0
    · rw [if_pos ⟨h,ha,k,hh h k⟩,if_pos (hc.mp h),if_pos (hf.mp k),doubleWeightLocal,ordering_edges,drift_edges,ha]
      simp only [he,Finset.prod_empty,mul_one]
      simp [edgeWeight,history,emptyHistory,amplitude,show starAt X (quiet X n) = n from rfl]
    · rw [if_neg (fun e => k e.2.2.1),if_neg (mt hf.mpr k),mul_zero]
  · rw [if_neg (fun e => h e.1),if_neg (mt hc.mpr h),zero_mul]

end
end PolymerGas.Point
