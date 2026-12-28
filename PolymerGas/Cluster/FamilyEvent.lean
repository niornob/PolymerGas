import PolymerGas.Cluster.Projection
import PolymerGas.Cluster.AbsoluteLog

/-! A selected collection of nonempty large families. Constraints and complex
phases are absorbed in c. The denominator here is the small gas alone. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P I : Type} [Fintype P]
  (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)
  (b d : I → ℝ) (c : Finset I → ℂ) (w : Finset I → P → ℂ)

theorem family_event (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) (E : Finset (Finset I)) (hn : ∀ t ∈ E, ∀ i ∈ t, 0 ≤ b i)
    (hc : ∀ t ∈ E, ‖c t‖ ≤ ∏ i ∈ t, b i)
    (hw : ∀ t ∈ E, ∀ x, ‖w t x‖ ≤ 1)
    (hd : ∀ t ∈ E, changeCost z a (w t) ≤ ∑ i ∈ t, d i) :
    ‖(∑ t ∈ E, c t * partition ζ (change z (w t))) / partition ζ z‖ ≤
      ∑ t ∈ E, ∏ i ∈ t, dressed b d i := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [mul_div_assoc, norm_mul, mul_comm]
  have h := fixed_large_family ζ z a (w t) b d hs hb hk (hw t ht) t (hn t ht) (hd t ht)
  exact (mul_le_mul_of_nonneg_left (hc t ht) (norm_nonneg _)).trans (h.1.trans h.2)

theorem correction_mass (s : Finset I)
    (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1) (hk : KP ζ z a)
    (hn : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ t ∈ s.powerset.erase ∅, ‖c t‖ ≤ ∏ i ∈ t, b i)
    (hw : ∀ t ∈ s.powerset.erase ∅, ∀ x, ‖w t x‖ ≤ 1)
    (hd : ∀ t ∈ s.powerset.erase ∅, changeCost z a (w t) ≤ ∑ i ∈ t, d i)
    (hsmall : allowance s b d ≤ 1 / 2) :
    let M := remainderMass ζ z s b w
    (∀ n, ‖logTerm (remainder ζ z s c w) n‖ ≤ logMass M n) ∧
    Summable (logMass M) ∧ ∑' n, logMass M n ≤ 2 * allowance s b d := by
  obtain ⟨hl,hu⟩ := projection_bound ζ z a s b d c w hs hb hk hn hc hw hd
  obtain ⟨hm,ha,ht⟩ := absolute_log hl (hu.trans hsmall)
  exact ⟨hm,ha,ht.trans (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

end
end PolymerGas.Cluster
