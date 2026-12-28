import PolymerGas.Activity.Duration
import PolymerGas.Activity.Counting
import PolymerGas.Activity.Histories
import PolymerGas.Activity.Horizontal

/-! The sum over all nonzero histories at a horizontal site is uniform in
the number of slices. This holds for the actual electric and magnetic weights. -/

namespace PolymerGas.Activity
open Gas Quantum
open scoped Classical
noncomputable section

variable {M m N : ℕ} [NeZero M] [NeZero m] [NeZero N] {β τ s : ℝ} {t : ZMod M → ℝ}

structure SliceBound (t : ZMod M → ℝ) (s : ℝ) (w : ZMod M → ZMod N → ℂ) : Prop where
  zero : ∀ i, w i 0 = 1
  mass : ∀ i, (∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖w i j‖) ≤ Real.exp (t i * s) - 1

theorem source_pair (g h : ZMod N → ℂ) (hg : g 0 = 0) (hh : h 0 = 0)
    (hs : ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g j‖ + ‖h j‖) ≤ s) :
    (∑ j, ‖g j‖) ≤ s ∧ (∑ j, ‖h j‖) ≤ s := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),hg,hh,norm_zero,add_zero,sub_zero,
    Finset.sum_add_distrib] at hs
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) hs,
    le_trans (le_add_of_nonneg_left (by positivity)) hs⟩

theorem slice_weights (ht : Durations m t β τ) (hs : 0 ≤ s)
    (hq : Real.exp (2*τ*s) - 1 < 1) (p : ℕ) (g : ZMod N → ℂ) (hg : ∑ j, ‖g j‖ ≤ s) :
    SliceBound t s (fun i => electric (Vpar (t i) g)) ∧
    SliceBound t s (fun i => magnetic (Wperp p (t i) g)) := by
  have he (i) : Real.exp (t i * s) - 1 < 1 :=
    lt_of_le_of_lt (sub_le_sub (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (ht.le i) hs)) le_rfl) hq
  have hv (i) := horizontal_coefficients g (ht.nonneg i) hg (he i)
  have hw (i) := magnetic_coefficients p g (ht.nonneg i) hg (he i)
  exact ⟨⟨fun i => electric_zero _ (hv i).1,fun i => (hv i).2⟩,
    ⟨fun i => magnetic_zero _ (hw i).1,fun i => (hw i).2⟩⟩

abbrev History (M N : ℕ) [NeZero M] (b : ZMod m) := ↥(slices M b) → ZMod N

def siteMass (b : ZMod m) (w : ZMod M → ZMod N → ℂ) (x : History M N b) :=
  ∏ i : ↥(slices M b), ‖w i.val (x i)‖

theorem history_bound (ht : Durations m t β τ) (hs : 0 ≤ s) (b : ZMod m)
    (w : ZMod M → ZMod N → ℂ) (hw : SliceBound t s w)
    (S : Finset (History M N b)) (hn : ∀ x ∈ S, x ≠ 0) :
    (∑ x ∈ S, siteMass b w x) ≤ Real.exp (2*τ*s) - 1 := by
  have sub : S ⊆ Finset.univ.erase 0 := fun x hx =>
    Finset.mem_erase.mpr ⟨hn x hx, Finset.mem_univ _⟩
  have h := horizontal_histories (fun i : ↥(slices M b) => w i.val)
    (fun i => t i.val) s (fun i => hw.zero _) (fun i => hw.mass _)
  have hu : ∑ i : ↥(slices M b), t i.val ≤ 2*τ := by
    exact (Finset.sum_attach (slices M b) t).trans_le (ht.bounds b).2
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans (h.trans
      (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu hs)) le_rfl))

variable {H : Type} [Fintype H] (b : H → ZMod m) (w : H → ZMod M → ZMod N → ℂ)

theorem horizontal_total (ht : Durations m t β τ) (hs : 0 ≤ s)
    (hw : ∀ j, SliceBound t s (w j)) (S : Finset (∀ j, History M N (b j)))
    (hn : ∀ x ∈ S, ∀ j, x j ≠ 0) :
    (∑ x ∈ S, ∏ j, siteMass (b j) (w j) (x j)) ≤ (Real.exp (2*τ*s) - 1) ^ Fintype.card H := by
  refine (projected_product S id (fun j => siteMass (b j) (w j)) (Set.injOn_id _)
    (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
  intro j _
  apply history_bound ht hs _ _ (hw j)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact hn y hy j

end
end PolymerGas.Activity
