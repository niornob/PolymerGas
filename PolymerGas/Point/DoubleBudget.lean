import PolymerGas.Point.DoubleRatio
import PolymerGas.Point.DriftEdges

/-! Each active edge and each nonzero center contributes once to the absolute bound. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (m : X.Col ((0:ℤ)+1+1))

def doubleFixed (u : ZMod M → Layer X) (v : FacePowers X M) :=
  if charge X u = l ∧ active X u = E ∧ faceCharge X v = m ∧ Balanced X u v then
    doubleWeightLocal X β J K g f u v else 0

def doubleGrouped (M : ℕ) [NeZero M] :=
  ∑ u : ZMod M → Layer X, ∑ v : FacePowers X M, doubleFixed X β J K g f l E m u v

theorem double_fixed_norm (u : ZMod M → Layer X) (v : FacePowers X M) :
    ‖doubleFixed X β J K g f l E m u v‖ ≤
      starTerm X β J l (starAt X u) * edgeTerm X β g f E (edgeAt X u) *
        faceTerm X β K m (faceAt X v) := by
  unfold doubleFixed
  split
  · next h =>
      obtain ⟨rfl,rfl,rfl,_⟩ := h
      have ha : ∀ a, ∑ i, starAt X u a i = charge X u a := fun a => (charge_at X u a).symm
      have he : ∀ b, edgeAt X u b ≠ emptyHistory (Slots M) N ↔ b ∈ active X u :=
        fun b => (mem_active X u b).symm
      have hc : ∀ c, ∑ i, faceAt X v c i = faceCharge X v c := by
        intro c
        simp [faceAt,faceCharge,Finset.sum_apply]
      rw [starTerm,if_pos ha,edgeTerm,if_pos he,faceTerm,if_pos hc,doubleWeightLocal,
        norm_mul,drift_norm,mul_one,norm_mul,ordering_norm,mul_one,norm_mul,norm_mul,
        norm_prod,norm_prod,norm_prod]
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (star_term_nonneg X β J l _) (edge_term_nonneg X β g f E _))
      (face_term_nonneg X β K m _)

theorem double_budget (M : ℕ) [NeZero M] {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    (∑ u : ZMod M → Layer X, ∑ v : FacePowers X M, ‖doubleFixed X β J K g f l E m u v‖) ≤
      ratio N β B ^ ((occupied l).card + (occupied m).card) * (Real.exp (β*s)-1)^E.card := by
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    double_fixed_norm X β J K g f l E m u v).trans ?_
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,independent_sum,pow_add,mul_right_comm (ratio N β B ^ _)]
  have hq := (ratio_range (N := N) hb hB).1
  have he := edges_bound X β g f E M hb hg hf hs
  have hn := Finset.sum_nonneg (s := Finset.univ) fun z _ => edge_term_nonneg (M := M) X β g f E z
  exact mul_le_mul
    (mul_le_mul (stars_bound X β J l M hb hj hjb) he hn (pow_nonneg hq _))
    (faces_bound X β K m M hb hk hkb)
    (Finset.sum_nonneg fun v _ => face_term_nonneg X β K m _)
    (mul_nonneg (pow_nonneg hq _) (hn.trans he))

theorem double_activity (M : ℕ) [NeZero M] {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    ‖doubleGrouped X β J K g f l E m M‖ ≤ ratio N β B ^ ((occupied l).card + (occupied m).card) *
      (Real.exp (β*s)-1)^E.card :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans
    (double_budget X β J K g f l E m M hb hB hj hjb hk hkb hg hf hs))

end
end PolymerGas.Point
