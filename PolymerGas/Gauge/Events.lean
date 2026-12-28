import PolymerGas.Gauge.Restriction

/-! The two finite probability bounds needed for a prescribed twist. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

def event {I : Type} [Fintype I] (w : I → ℝ) (A : I → Prop) : ℝ :=
  ∑ i, if A i then w i else 0

section
variable {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)

include hw in
theorem event_nonneg (A : I → Prop) : 0 ≤ event w A :=
  Finset.sum_nonneg fun i _ => by split; exact hw i; exact le_rfl

include hs in
theorem event_compl (A : I → Prop) : event w (fun i => ¬ A i) = 1 - event w A := by
  rw [eq_sub_iff_add_eq, ← hs, event, event, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : A i <;> simp [h]

include hw in
theorem event_le {A B : I → Prop} (h : ∀ i, A i → B i) : event w A ≤ event w B := by
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : A i
  · simp [ha, h i ha]
  · simp only [if_neg ha]
    split
    · exact hw i
    · exact le_rfl

include hw hs in
theorem event_le_one (A : I → Prop) : event w A ≤ 1 :=
  sub_nonneg.mp ((event_compl hs A) ▸ event_nonneg hw (fun i => ¬ A i) : 0 ≤ 1 - event w A)

end

variable {N : ℕ} [NeZero N] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)
    (ht : 0 ≤ t) (ξ : X.Col (p+1+1)) (hξ : X.d (p+1+1) ξ = 0)

def nonzeroProb := event (openLaw t X p) fun y => image X p y ≠ ⊥
def ontoProb := event (openLaw t X p) fun y => image X p y = ⊤
def ratio := shiftedZ t X p ξ / Z X p (fun _ => 1) t

include ht in
theorem open_nonneg (y : OpenSet X p) : 0 ≤ openLaw t X p y := by
  rw [← open_marginal]
  exact Finset.sum_nonneg fun φ _ => joint_nonneg t X p ht φ y

theorem ratio_pos : 0 < ratio t X p ξ :=
  div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) (Z_pos _ _ _ _)

include ht in
theorem ratio_le_one : ratio t X p ξ ≤ 1 := by
  rw [ratio, twist_probability]
  exact event_le_one (open_nonneg t X p ht) (open_total t X p) (solvable X p ξ)

include ht hξ in
theorem twist_lower : 1 - nonzeroProb t X p ≤ ratio t X p ξ := by
  rw [nonzeroProb, ← event_compl (open_total t X p), ratio, twist_probability]
  exact event_le (B := solvable X p ξ) (open_nonneg t X p ht)
    fun y h => off_nonzero X p y ξ hξ (not_not.mp h)

include ht hξ in
theorem twist_upper (hn : ξ ∉ LinearMap.range (X.d (p+1))) :
    ratio t X p ξ ≤ 1 - ontoProb t X p := by
  rw [ontoProb, ← event_compl (open_total t X p), ratio, twist_probability]
  exact event_le (A := solvable X p ξ) (open_nonneg t X p ht)
    fun y h he => hn ((on_surjective X p y ξ hξ he).mp h)

end
end PolymerGas.Gauge
