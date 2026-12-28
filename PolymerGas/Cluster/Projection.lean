import PolymerGas.Cluster.Ratio
import PolymerGas.Cluster.Correction

/-! Projection with a finite family of large polymers. A forbidden family
is represented by amplitude zero. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P I : Type} [Fintype P]
  (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)
  (s : Finset I) (b d : I → ℝ) (c : Finset I → ℂ) (w : Finset I → P → ℂ)

def projected :=
  ∑ t ∈ s.powerset, c t * partition ζ (change z (w t))

def relative (t : Finset I) :=
  c t * (partition ζ (change z (w t)) / partition ζ z)

def remainder := ∑ t ∈ s.powerset.erase ∅, relative ζ z c w t

def remainderMass :=
  ∑ t ∈ s.powerset.erase ∅, absoluteRatio ζ z (w t) * (∏ i ∈ t, b i)

def allowance := Real.exp (∑ i ∈ s, dressed b d i) - 1

omit [Fintype P] in
theorem nonempty_families (hn : ∀ i ∈ s, 0 ≤ b i) :
    (∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, dressed b d i) ≤ allowance s b d := by
  have he : (∅ : Finset I) ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [allowance, le_sub_iff_add_le, Real.exp_sum]
  have h := Finset.sum_erase_add _ (fun t => ∏ i ∈ t, dressed b d i) he
  simp only [Finset.prod_empty] at h
  rw [h, ← Finset.prod_one_add]
  refine Finset.prod_le_prod ?_ ?_
  · intro i hi
    exact add_nonneg zero_le_one (mul_nonneg (hn i hi) (Real.exp_pos _).le)
  · intro i _
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem projection_identity (hz : partition ζ z ≠ 0) (hc : c ∅ = 1) (hw : ∀ x, w ∅ x = 1) :
    projected ζ z s c w = partition ζ z * (1 + remainder ζ z s c w) := by
  have he : (∅ : Finset I) ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have heq : change z (w ∅) = z := funext fun x => by rw [change,hw,one_mul]
  rw [projected, ← Finset.sum_erase_add _ _ he, hc, heq, one_mul, remainder, mul_add,
    mul_one, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [relative, mul_left_comm, mul_div_cancel₀ _ hz]

variable (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1) (hk : KP ζ z a)
    (hn : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ t ∈ s.powerset.erase ∅, ‖c t‖ ≤ ∏ i ∈ t, b i)
    (hw : ∀ t ∈ s.powerset.erase ∅, ∀ x, ‖w t x‖ ≤ 1)
    (hd : ∀ t ∈ s.powerset.erase ∅, changeCost z a (w t) ≤ ∑ i ∈ t, d i)

include hs hb hk hn hc hw hd in
theorem projection_bound :
    ‖remainder ζ z s c w‖ ≤ remainderMass ζ z s b w ∧
    remainderMass ζ z s b w ≤ allowance s b d := by
  have bound (t : Finset I) (ht : t ∈ s.powerset.erase ∅) :=
    fixed_large_family ζ z a (w t) b d hs hb hk (hw t ht) t
      (fun i hi => hn i (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2 hi)) (hd t ht)
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    rw [relative, norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hc t ht) (norm_nonneg _)).trans (bound t ht).1
  · exact (Finset.sum_le_sum fun t ht => (bound t ht).2).trans (nonempty_families s b d hn)

include hs hb hk hn hc hw hd in
theorem quantum_projection (hc₀ : c ∅ = 1) (hw₀ : ∀ x, w ∅ x = 1)
    (hsmall : allowance s b d ≤ 1 / 2) :
    let R := remainder ζ z s c w
    projected ζ z s c w = partition ζ z * (1 + R) ∧
    ‖R‖ ≤ remainderMass ζ z s b w ∧ remainderMass ζ z s b w ≤ allowance s b d ∧
    Summable (fun n => ‖logTerm R n‖) ∧ HasSum (logTerm R) (Complex.log (1 + R)) ∧
    ‖Complex.log (1 + R)‖ ≤ 2 * ‖R‖ ∧
    Complex.exp (clusterLog ζ z + Complex.log (1 + R)) = projected ζ z s c w ∧
    projected ζ z s c w ≠ 0 := by
  obtain ⟨_,_,he,hz,_⟩ := kp_expansion ζ z a hs hb hk
  have hid := projection_identity ζ z s c w hz hc₀ hw₀
  obtain ⟨h₁,h₂⟩ := projection_bound ζ z a s b d c w hs hb hk hn hc hw hd
  obtain ⟨hl,ha,hlog,hexp⟩ := large_log (h₁.trans (h₂.trans hsmall))
  have eq : Complex.exp (clusterLog ζ z + Complex.log (1 + remainder ζ z s c w)) =
      projected ζ z s c w := by rw [Complex.exp_add,he,hexp,hid]
  exact ⟨hid,h₁,h₂,ha,hl,hlog,eq, eq ▸ Complex.exp_ne_zero _⟩

end
end PolymerGas.Cluster
