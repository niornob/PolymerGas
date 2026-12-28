import PolymerGas.Point.PointReference

/-! Control the reference factor by counting unrestricted link labels and bounding each star. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] (β : ℝ)
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ)

theorem flat_bound (N D L : ℕ) [NeZero N] [NeZero L] :
    flatCount N D L ≤ N ^ (L^D * D) := by
  have hc : flatCount N D L ≤ Nat.card (Link D L → ZMod N) :=
    Nat.card_le_card_of_injective (fun z : LinearMap.ker ((torus (ZMod N) D L).d (0+1)) =>
      z.val) Subtype.val_injective
  change _ ≤ Nat.card (Cell D L (1:ℕ) → ZMod N) at hc
  rwa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, card_cell,
    Nat.choose_one_right] at hc

theorem star_log_bounds (N : ℕ) [NeZero N] {j : ℝ} (hb : 0 ≤ β) (hj : 0 ≤ j) :
    0 ≤ Real.log (starBase N β j) ∧ Real.log (starBase N β j) ≤ β*j := by
  have hm := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hb hj))
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  constructor
  · exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hm (by positivity)))
  · refine (Real.log_le_log (base_pos hb hj) ?_).trans_eq (Real.log_exp (β*j))
    unfold starBase
    linarith [div_le_self hm hn]

def referenceCost (N D : ℕ) (β B U : ℝ) :=
  D * Real.log N + β * (D.choose 2 * U) + β * B

theorem reference_size (N : ℕ) [NeZero N] {B U : ℝ} (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hu : ∀ c, K c ≤ U) :
    ‖(referenceLog β J K N : ℂ)‖ ≤ referenceCost N D β B U * (L:ℝ)^D := by
  have hn : (1:ℝ) ≤ flatCount N D L := by exact_mod_cast flat_pos N D L
  have hl := Real.log_nonneg hn
  have hz : ∀ a, 0 ≤ Real.log (starBase N β (J a)) :=
    fun a => (star_log_bounds β N hb (hj a)).1
  have hp : 0 ≤ referenceLog β J K N := add_nonneg
    (add_nonneg hl (mul_nonneg hb (Finset.sum_nonneg fun c _ => hk c)))
    (Finset.sum_nonneg fun a _ => hz a)
  have hc := Real.log_le_log (zero_lt_one.trans_le hn) (Nat.cast_le.mpr (flat_bound N D L))
  rw [Nat.cast_pow, Real.log_pow] at hc
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hu c)
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    (star_log_bounds β N hb (hj a)).2.trans (mul_le_mul_of_nonneg_left (hjb a) hb))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  refine (add_le_add (add_le_add hc (mul_le_mul_of_nonneg_left ht hb)) hv).trans_eq ?_
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,
    nsmul_eq_mul,nsmul_eq_mul]
  have h₂ : Fintype.card (Tile D L) = L^D * D.choose 2 := card_cell D L 2
  have h₀ : Fintype.card (Vtx D L) = L^D * D.choose 0 := card_cell D L 0
  rw [h₂,h₀,Nat.choose_zero_right,referenceCost]
  push_cast
  ring

end
end PolymerGas.Point
