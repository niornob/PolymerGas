import PolymerGas.Thermal.ProjectedChange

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

include hs hb hk hw hf hn hc he hd hC hsmall in
theorem projected_tail (hc₀ : c ∅ = 1) (hw₀ : ∀ x, w ∅ x = 1)
    (hm : ∑ i ∈ s.filter E, dressed b d i ≤ C)
    (ht : ∑ i ∈ s, dressed b d i ≤ Real.log (3/2))
    (hp : ((projected K z s c w - projected K (change z f) s c' w) /
      projected K z s c w).re ≤ 1) :
    ((projected K z s c w - projected K (change z f) s c' w) /
      projected K z s c w).re ≤ 9 * C := by
  by_cases hl : C ≤ 1
  · let B := ∑ i ∈ s, dressed b d i
    let Z := projected K z s c w
    let Z' := projected K (change z f) s c' w
    let X := partition K z
    have hx : X ≠ 0 := (kp_expansion K z a hs hb hk).2.2.2.1
    have hnum : ‖(Z - Z') / X‖ ≤ (3 * C) * Real.exp B := by
      refine (projected_difference K z a s b d c c' w f E hs hb hk hw hf hn hc he hd
        hC hsmall hl).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      linarith
    obtain ⟨h₁,h₂⟩ := projection_bound K z a s b d c w hs hb hk
      (fun i _ => hn i) (fun t _ => hc t) (fun t _ => hw t) (fun t _ => hd t)
    have hden : 2 - Real.exp B ≤ ‖Z / X‖ := by
      unfold Z X
      rw [projection_identity K z s c w hx hc₀ hw₀,mul_div_cancel_left₀ _ hx]
      exact relative_lower (h₁.trans h₂)
    obtain ⟨hd₀,hr⟩ := ratio_estimate (y := 3*C) ht (by positivity)
    refine (Complex.re_le_norm _).trans ?_
    change ‖(Z - Z') / Z‖ ≤ _
    rw [← div_div_div_cancel_right₀ hx (Z - Z') Z, norm_div]
    exact (div_le_div₀ (by positivity) hnum hd₀ hden).trans (hr.trans_eq (by ring))
  · linarith

end
end PolymerGas.Thermal
