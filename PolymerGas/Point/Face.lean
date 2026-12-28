import PolymerGas.Point.PathFactor
import PolymerGas.Activity.ZeroProduct

/-! A face pays the full static energy unless an incident edge carries an active insertion. -/

namespace PolymerGas.Point
open Quantum Cubical
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M]

def faceWeight (β K : ℝ) (σ : ZMod N) (a : ZMod M → ZMod N) :=
  ∏ i, Gas.magnetic (Wpar (↑(β/M : ℝ)) K) (σ - a i)

omit [NeZero N] in
theorem face_le_one {β K : ℝ} (hb : 0 ≤ β) (hk : 0 ≤ K) (σ : ZMod N) (a : ZMod M → ZMod N) :
    ‖faceWeight β K σ a‖ ≤ 1 := by
  rw [faceWeight,norm_prod]
  refine Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [Activity.vertical_norm]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (by split <;> positivity))

omit [NeZero N] in
theorem face_static (β K : ℝ) {σ : ZMod N} (hσ : σ ≠ 0) :
    ‖faceWeight (M := M) β K σ 0‖ = Real.exp (-β * K) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [faceWeight,norm_prod]
  simp only [Pi.zero_apply,sub_zero,Activity.vertical_norm,if_neg hσ,Finset.prod_const,
    Finset.card_univ,ZMod.card,← Real.exp_nat_mul]
  congr 1
  field_simp

def edgeAt (X : Cellular (ZMod N)) (u : ZMod M → Layer X) (b : X.cell ((0:ℤ)+1)) :
    EdgeHistory N M := Sum.elim (fun i => (u i).2.1 b) (fun i => (u i).2.2 b)

def untouched (X : Cellular (ZMod N)) (u : ZMod M → Layer X) (c : X.cell ((0:ℤ)+1+1)) :=
  ∀ b, X.bd ((0:ℤ)+1) b c ≠ 0 → edgeAt X u b = emptyHistory (Slots M) N

omit [NeZero N] [NeZero M] in
theorem no_drift (X : Cellular (ZMod N)) (u : ZMod M → Layer X) (c : X.cell ((0:ℤ)+1+1))
    (h : untouched X u c) : (fun i => drift X u i c) = 0 := by
  funext i
  rw [drift,Cellular.d_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : X.bd ((0:ℤ)+1) b c = 0
  · rw [hb,zero_mul]
  have he (j) : (u j).2.1 b = none := congrFun (h b hb) (.inl j)
  simp [arc, Finset.sum_apply,exponent,he,power]

end
end PolymerGas.Point
