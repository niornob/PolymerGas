import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Real.Basic

/-! Conditional influences on a positive lattice measure. The prefix Z and
the remaining sites T may each be a singleton. Neither needs a product law. -/
namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [Fintype I]

def mean (w f : I → ℝ) := (∑ i, w i * f i) / ∑ i, w i

theorem total_pos [Nonempty I] {w : I → ℝ} (hw : ∀ i, 0 < w i) : 0 < ∑ i, w i :=
  Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty

/-- Holley comparison without requiring the two normalizers to agree. -/
theorem mean_compare [Nonempty I] [DistribLattice I] {w v f g : I → ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfg : ∀ i j, i ≤ j → f i ≤ g j)
    (h : ∀ i j, w i * v j ≤ w (i ⊓ j) * v (i ⊔ j)) :
    mean w f ≤ mean v g := by
  unfold mean
  rw [div_le_div_iff₀ (total_pos hw) (total_pos hv), mul_comm (∑ i, v i * g i)]
  apply four_functions_theorem_univ (fun i => w i * f i) v w (fun i => v i * g i)
    (fun i => mul_nonneg (hw i).le (hf i)) (fun i => (hv i).le)
    (fun i => (hw i).le) (fun i => mul_nonneg (hv i).le (hg i))
  intro i j
  rw [mul_right_comm, ← mul_assoc]
  exact mul_le_mul (h i j) (hfg i _ le_sup_left) (hf i)
    (mul_nonneg (hw _).le (hv _).le)

variable {Z T : Type} [Fintype T]

def sliceMass (w : Z × Bool × T → ℝ) (e : Bool) (z : Z) :=
  ∑ t, w (z, e, t)

def prefixMass (w : Z × Bool × T → ℝ) (z : Z) :=
  sliceMass w false z + sliceMass w true z

def branch (w F : Z × Bool × T → ℝ) (e : Bool) (z : Z) :=
  mean (fun t => w (z, e, t)) (fun t => F (z, e, t))

def bitMean [Fintype Z] (w F : Z × Bool × T → ℝ) (e : Bool) :=
  (∑ z, ∑ t, w (z, e, t) * F (z, e, t)) / ∑ z, sliceMass w e z

variable {w F : Z × Bool × T → ℝ} (hw : ∀ x, 0 < w x)

include hw in
theorem slice_pos [Nonempty T] (e : Bool) (z : Z) : 0 < sliceMass w e z :=
  total_pos (fun t => hw (z,e,t))

include hw in
theorem bitMean_eq [Fintype Z] [Nonempty T] (F : Z × Bool × T → ℝ) (e : Bool) :
    bitMean w F e = mean (sliceMass w e) (branch w F e) := by
  unfold bitMean mean
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  change _ = sliceMass w e z * (_ / sliceMass w e z)
  rw [mul_div_cancel₀ _ (slice_pos hw e z).ne']

variable [DistribLattice Z] [DistribLattice T]
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))

include hw hl in
theorem slice_cross {a b : Bool} (hab : a ≤ b) (z u : Z) :
    sliceMass w a z * sliceMass w b u ≤
      sliceMass w a (z ⊓ u) * sliceMass w b (z ⊔ u) := by
  unfold sliceMass
  apply four_functions_theorem_univ _ _ _ _ (fun t => (hw _).le) (fun t => (hw _).le)
    (fun t => (hw _).le) (fun t => (hw _).le)
  intro s t
  have h := hl (z,a,s) (u,b,t)
  change _ ≤ w (z ⊓ u, a ⊓ b, s ⊓ t) * w (z ⊔ u, a ⊔ b, s ⊔ t) at h
  rwa [inf_eq_left.mpr hab, sup_eq_right.mpr hab] at h

variable [Nonempty T] (hf : 0 ≤ F) (hm : Monotone F)

include hw hl hf hm in
theorem branch_le {a b : Bool} (hab : a ≤ b) {z u : Z} (hzu : z ≤ u) :
    branch w F a z ≤ branch w F b u := by
  apply mean_compare (fun t => hw (z,a,t)) (fun t => hw (u,b,t))
    (fun t => hf _) (fun t => hf _) (fun s t h => hm (show (z,a,s) ≤ (u,b,t) from ⟨hzu,hab,h⟩))
  intro s t
  have h := hl (z,a,s) (u,b,t)
  change _ ≤ w (z ⊓ u, a ⊓ b, s ⊓ t) * w (z ⊔ u, a ⊔ b, s ⊔ t) at h
  rwa [inf_eq_left.mpr hab, sup_eq_right.mpr hab, inf_eq_left.mpr hzu,
    sup_eq_right.mpr hzu] at h

include hw hl hf hm in
/-- Average the two forced branches with the same *unconditional* prefix law. -/
theorem prefix_influence [Fintype Z] [Nonempty Z] :
    let D := mean (prefixMass w) (fun z => branch w F true z - branch w F false z)
    0 ≤ D ∧ D ≤ bitMean w F true - bitMean w F false := by
  have hp (z : Z) : 0 < prefixMass w z :=
    add_pos (slice_pos hw false z) (slice_pos hw true z)
  have hb (e : Bool) : 0 ≤ branch w F e := fun z =>
    div_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (hw (z,e,t)).le (hf _))
      (slice_pos hw e z).le
  have hu : mean (prefixMass w) (branch w F true) ≤ bitMean w F true := by
    rw [bitMean_eq hw]
    apply mean_compare hp (slice_pos hw true) (hb true) (hb true)
      (fun _ _ => branch_le hw hl hf hm le_rfl)
    intro z u
    unfold prefixMass
    rw [add_mul, add_mul]
    exact add_le_add (slice_cross hw hl (show false ≤ true by decide) z u)
      (slice_cross hw hl le_rfl z u)
  have hd : bitMean w F false ≤ mean (prefixMass w) (branch w F false) := by
    rw [bitMean_eq hw]
    apply mean_compare (slice_pos hw false) hp (hb false) (hb false)
      (fun _ _ => branch_le hw hl hf hm le_rfl)
    intro z u
    unfold prefixMass
    rw [mul_add, mul_add]
    exact add_le_add (slice_cross hw hl le_rfl z u)
      (slice_cross hw hl (show false ≤ true by decide) z u)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hp z).le
      (sub_nonneg.mpr (branch_le hw hl hf hm (by decide) le_rfl))) (total_pos hp).le
  · simpa only [mean, mul_sub, Finset.sum_sub_distrib, sub_div] using sub_le_sub hu hd

end
end PolymerGas.Percolation
