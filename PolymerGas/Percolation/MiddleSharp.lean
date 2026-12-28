import PolymerGas.Percolation.Derivative
import PolymerGas.Percolation.Axes
import PolymerGas.Percolation.CriticalLaw

/-! The two increasing image events have common influence across the
middle plaquettes. The derivative bound is uniform in the log odds. -/
namespace PolymerGas.Gauge
open Cubical Percolation Filter Topology
open scoped Classical
noncomputable section
variable (N p : ℕ) [Fact N.Prime] (e : Bool) (n : ℕ)
local notation "X" => middle N p n

def imageEvent (x : OpenSet X p) : Prop :=
  if e then image (X) p x = ⊤ else image (X) p x ≠ ⊥

local notation "F" => eventBit (imageEvent N p e n)

omit [Fact N.Prime] in
theorem imageEvent_mono : Monotone (F) := by
  apply eventBit_mono
  intro x y h
  cases e
  · exact image_ne_bot_mono _ _ h
  · exact image_eq_top_mono _ _ h

omit [Fact N.Prime] in
theorem imageEvent_bit (x : OpenSet X p) : (F) x = 0 ∨ (F) x = 1 := by
  unfold eventBit
  split <;> simp

theorem common_influence (u : ℝ) (i j : (X).cell (p+1+1)) :
    siteInfluence (oddsLaw u (X) p) (F) i = siteInfluence (oddsLaw u (X) p) (F) j := by
  let G (t : ℕ) := eventBit (fun s => if e then s = ambientDim (X) p else s ≠ 0) t
  have hf : (F) = fun x => G (imageDim (X) p x) := by
    funext x
    cases e <;> simp [G,eventBit,imageEvent,imageDim_zero,imageDim_full]
  rw [hf]
  obtain ⟨σ,v,h⟩ := cell_transitive N (d := 2*(p+2)) (L := n+3)
    (q := (p:ℤ)+1+1) i j
  let A := axisAction N (2*(p+2)) (n+3) σ
  let B := translation N (2*(p+2)) (n+3) v
  have ht := (B.influence_act p u G (A.perm _ i)).trans (A.influence_act p u G i)
  rw [show B.perm _ (A.perm _ i) = j from h] at ht
  exact ht.symm

def imageCurve (u : ℝ) := event (oddsLaw u (X) p) (imageEvent N p e n)

theorem imageCurve_range (u : ℝ) : 0 ≤ imageCurve N p e n u ∧ imageCurve N p e n u ≤ 1 :=
  ⟨event_nonneg (fun x => (oddsLaw_pos u (X) p x).le) _,
    event_le_one (fun x => (oddsLaw_pos u (X) p x).le) (oddsLaw_total _ _ _) _⟩

theorem imageCurve_mono : Monotone (imageCurve N p e n) := by
  unfold imageCurve
  simp_rw [event_mean]
  apply mean_mono _ _ _ _ (imageEvent_mono N p e n)
  intro x
  rcases imageEvent_bit N p e n x with h|h <;> simp [h]

theorem imageCurve_deriv (u : ℝ) :
    HasDerivAt (imageCurve N p e n) (response (X) p (F) u) u := by
  unfold imageCurve
  simp_rw [event_mean]
  exact mean_deriv _ _ _ _

omit [Fact N.Prime] in
theorem middle_card_ge : n ≤ Fintype.card ((X).cell (p+1+1)) := by
  have h : Fintype.card ((X).cell (p+1+1)) = (n+3)^(2*(p+2)) * (2*(p+2)).choose (p+2) :=
    card_cell _ _ (p+2)
  rw [h]
  exact le_trans (Nat.le_add_right n 3) ((Nat.le_self_pow (by omega : 2*(p+2) ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))))

theorem imageCurve_sharp (a b : ℝ) {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    ∀ᶠ l : ℕ in atTop, ∀ u : ℝ, a ≤ u → u ≤ b →
      ε ≤ imageCurve N p e l u → imageCurve N p e l u ≤ 1-ε →
      R < response (middle N p l) p (eventBit (imageEvent N p e l)) u := by
  obtain ⟨B,hB⟩ := response_growth N a b he hr
  obtain ⟨m,hm⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop m] with l hl
  intro u ha hb hlo hhi
  unfold imageCurve at hlo hhi
  rw [event_mean] at hlo hhi
  exact hB _ p _ u (hm.trans_le (Nat.cast_le.mpr (hl.trans (middle_card_ge N p l)))) ha hb
    (imageEvent_bit N p e l) (imageEvent_mono N p e l) (common_influence N p e l u) hlo hhi

end
end PolymerGas.Gauge
