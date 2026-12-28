import PolymerGas.Gauge.Events

/-! Disjoint sets of plaquettes are hit independently in a product law.
The auxiliary event forces a further disjoint set to be closed. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype C] (w : C → Bool → ℝ)

def productLaw (y : C → Bool) := ∏ c, w c (y c)
def shut (B : Finset C) (y : C → Bool) := ∀ c ∈ B, y c = false
def hits (B : I → Finset C) (S : Finset I) (y : C → Bool) := ∀ i ∈ S, ¬ shut (B i) y

variable (hw : ∀ c, ∑ b, w c b = 1)
include hw

theorem shut_probability (U : Finset C) :
    event (productLaw w) (shut U) = ∏ c ∈ U, w c false := by
  let f := fun c b => if c ∈ U ∧ b ≠ false then (0 : ℝ) else w c b
  have he (y : C → Bool) :
      (if shut U y then productLaw w y else 0) = ∏ c, f c (y c) := by
    split
    · next h =>
      apply Finset.prod_congr rfl
      intro c _
      exact (if_neg (fun k => k.2 (h c k.1))).symm
    · next h =>
      unfold shut at h
      push Not at h
      obtain ⟨c,hc,hy⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      simp [f,hc,hy]
  have hf (c : C) : ∑ b, f c b = if c ∈ U then w c false else 1 := by
    by_cases h : c ∈ U
    · simp [f,h]
    · simpa only [f,h,false_and,if_false] using hw c
  simp only [event, he, ← Fintype.prod_sum f, hf, ← Finset.prod_filter]
  simp

theorem disjoint_hits (B : I → Finset C) (S : Finset I)
    (hd : (S : Set I).Pairwise (fun i j => Disjoint (B i) (B j))) (U : Finset C)
    (hu : ∀ i ∈ S, Disjoint U (B i)) :
    event (productLaw w) (fun y => shut U y ∧ hits B S y) =
      (∏ c ∈ U, w c false) * ∏ i ∈ S, (1 - ∏ c ∈ B i, w c false) := by
  induction S using Finset.induction_on generalizing U with
  | empty => simpa [hits] using shut_probability w hw U
  | @insert i S hi ih =>
    have hp : (S : Set I).Pairwise (fun i j => Disjoint (B i) (B j)) :=
      hd.mono (Finset.subset_insert _ _)
    have hU (j) (hj : j ∈ S) := hu j (Finset.mem_insert_of_mem hj)
    have hV (j) (hj : j ∈ S) : Disjoint (U ∪ B i) (B j) :=
      Finset.disjoint_union_left.mpr ⟨hU j hj, hd (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction)⟩
    have hs :
        event (productLaw w) (fun y => shut U y ∧ hits B (insert i S) y) =
          event (productLaw w) (fun y => shut U y ∧ hits B S y) -
          event (productLaw w) (fun y => shut (U ∪ B i) y ∧ hits B S y) := by
      rw [event, event, event, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      have h₁ : shut (U ∪ B i) y ↔ shut U y ∧ shut (B i) y := by
        simp [shut, or_imp, forall_and]
      have h₂ : hits B (insert i S) y ↔ ¬ shut (B i) y ∧ hits B S y := by simp [hits]
      by_cases h : shut (B i) y <;> simp [h₁,h₂,h]
      by_cases k : shut U y ∧ hits B S y <;> simp only [k, if_false, sub_self]
    rw [hs, ih hp U hU, ih hp (U ∪ B i) hV, Finset.prod_union (hu i (Finset.mem_insert_self _ _)),
      Finset.prod_insert hi]
    ring

theorem hits_probability (B : I → Finset C) (S : Finset I)
    (hd : (S : Set I).Pairwise (fun i j => Disjoint (B i) (B j))) :
    event (productLaw w) (hits B S) = ∏ i ∈ S, (1 - ∏ c ∈ B i, w c false) := by
  simpa [shut] using disjoint_hits w hw B S hd ∅ (by simp)

end
end PolymerGas.Gauge
