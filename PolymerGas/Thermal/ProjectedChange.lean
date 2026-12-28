import PolymerGas.Thermal.FixedChange
import PolymerGas.Thermal.MarkedFamilies

/-! A marked estimate for the exact large-family projection. A marked
large family vanishes, and every other family pays the small change cost. -/

namespace PolymerGas.Thermal
open Cluster
open scoped Classical
noncomputable section

variable {P I : Type} [Fintype P] (K : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)
    (s : Finset I) (b d : I → ℝ) (c c' : Finset I → ℂ) (w : Finset I → P → ℂ)
    (f : P → ℂ) (E : I → Prop)
    (hs : ∀ x y, K x y = K y x) (hb : ∀ x y, ‖1 + K x y‖ ≤ 1)
    (hk : KP K z a) (hw : ∀ t x, ‖w t x‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hn : ∀ i, 0 ≤ b i) (hc : ∀ t, ‖c t‖ ≤ ∏ i ∈ t, b i)
    (he : ∀ t, c' t = if ∃ i ∈ t, E i then 0 else c t)
    (hd : ∀ t, changeCost z a (w t) ≤ ∑ i ∈ t, d i)
    {C : ℝ} (hC : 0 ≤ C) (hsmall : changeCost z a f ≤ C) (hle : C ≤ 1)

include hs hb hk hw hf hn hc he hd hC hsmall hle

theorem difference_term (t : Finset I) :
    ‖(c t * partition K (change z (w t)) -
        c' t * partition K (change (change z f) (w t))) / partition K z‖ ≤
    (if ∃ i ∈ t, E i then ∏ i ∈ t, dressed b d i else 0) +
      2 * C * ∏ i ∈ t, dressed b d i := by
  have hp : 0 ≤ ∏ i ∈ t, dressed b d i :=
    Finset.prod_nonneg fun i _ => mul_nonneg (hn i) (Real.exp_pos _).le
  rw [he]
  split
  · rw [zero_mul,sub_zero,mul_div_assoc,norm_mul,mul_comm]
    obtain ⟨h₁,h₂⟩ := fixed_large_family K z a (w t) b d hs hb hk (hw t)
      t (fun i _ => hn i) (hd t)
    exact ((mul_le_mul_of_nonneg_left (hc t) (norm_nonneg _)).trans
      (h₁.trans h₂)).trans (le_add_of_nonneg_right (by positivity))
  · rw [zero_add,← mul_sub,mul_div_assoc,norm_mul]
    have ha := fixed_difference K z a (w t) f hs hb hk (hw t) hf hsmall hle (hd t)
    refine (mul_le_mul (hc t) ha (norm_nonneg _) (Finset.prod_nonneg fun i _ => hn i)).trans_eq ?_
    simp only [dressed, Finset.prod_mul_distrib, Real.exp_sum]
    ring

theorem projected_difference :
    ‖(projected K z s c w - projected K (change z f) s c' w) / partition K z‖ ≤
      ((∑ i ∈ s.filter E, dressed b d i) + 2 * C) *
        Real.exp (∑ i ∈ s, dressed b d i) := by
  have ha (i) : 0 ≤ dressed b d i := mul_nonneg (hn i) (Real.exp_pos _).le
  rw [projected,projected,← Finset.sum_sub_distrib,Finset.sum_div]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
    difference_term K z a b d c c' w f E hs hb hk hw hf hn hc he hd hC hsmall hle t)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_mul]
  exact add_le_add (marked_families s _ E ha)
    (mul_le_mul_of_nonneg_left (all_families s _ ha) (by positivity))

end
end PolymerGas.Thermal
