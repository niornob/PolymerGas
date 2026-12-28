import PolymerGas.Activity.Propagation
import PolymerGas.Activity.Vertical

/-! Block budgets for either Hamiltonian. Individual intervals may have zero length. -/

namespace PolymerGas.Activity
noncomputable section

variable {M m N : ℕ} [NeZero M] [NeZero m] {β τ : ℝ}

structure Durations (m : ℕ) [NeZero m] (t : ZMod M → ℝ) (β τ : ℝ) : Prop where
  blocks : m ≤ M
  pos : 0 < τ
  nonneg : ∀ i, 0 ≤ t i
  total : ∑ i, t i = β
  bounds : ∀ b : ZMod m, τ/2 ≤ ∑ i ∈ slices M b, t i ∧ (∑ i ∈ slices M b, t i) ≤ 2*τ

theorem equal_steps (ht : 0 < τ) (hb : τ ≤ β) (hm : m = ⌊β / τ⌋₊) (hM : m ≤ M) :
    Durations m (fun _ : ZMod M => β/M) β τ := by
  have hp := ht.trans_le hb
  refine ⟨hM, ht, fun _ => by positivity, ?_, fun b => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    field_simp
  · exact ⟨(slices_duration ht hb hm hM b).1,(slices_duration ht hb hm hM b).2.le⟩

theorem Durations.le {t : ZMod M → ℝ} (h : Durations m t β τ) (i : ZMod M) :
    t i ≤ 2*τ := by
  have hi := (slices_owner h.blocks i _).mpr rfl
  exact (Finset.single_le_sum (f := t) (fun j _ => h.nonneg j) hi).trans (h.bounds _).2

def occupiedTime (t : ZMod M → ℝ) (x : ZMod M → ZMod N) :=
  ∑ i, if x i = 0 then 0 else t i

theorem time_lower {t : ZMod M → ℝ} (ht : Durations m t β τ) {d : Bool}
    {D R : Finset (ZMod m)} {x : ZMod M → ZMod N} (h : Matches d D R x) :
    R.card * (τ/2) ≤ occupiedTime t x := by
  have h0 (i : ZMod M) : 0 ≤ (if x i = 0 then 0 else t i) := by
    split
    · exact le_rfl
    · exact ht.nonneg i
  have maps : ∀ i ∈ Finset.univ, (Cubical.TimeBlocks.balanced M m ht.blocks).owner i ∈ Finset.univ :=
    fun (_ : ZMod M) _ => Finset.mem_univ _
  rw [occupiedTime, ← Finset.sum_fiberwise_of_maps_to maps]
  have he (b : ZMod m) : Finset.univ.filter (fun i =>
      (Cubical.TimeBlocks.balanced M m ht.blocks).owner i = b) = slices M b := by
    ext i
    simp [slices_owner ht.blocks]
  simp_rw [he]
  calc
    _ = ∑ _ ∈ R, τ/2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ R, ∑ i ∈ slices M b, if x i = 0 then 0 else t i := by
      refine Finset.sum_le_sum fun b hb => (ht.bounds b).1.trans_eq ?_
      exact Finset.sum_congr rfl fun i hi => (if_neg (retained_persists h hb i hi)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun i _ => h0 i)

def cost (t : ZMod M → ℝ) (J : ℝ) (x : ZMod M → ZMod N) :=
  Real.exp (-J * occupiedTime t x)

theorem cost_bound {t : ZMod M → ℝ} (ht : Durations m t β τ) {d : Bool}
    {D R : Finset (ZMod m)} {x : ZMod M → ZMod N} (h : Matches d D R x)
    {J Jmin : ℝ} (hj : 0 ≤ Jmin) (hJ : Jmin ≤ J) :
    cost t J x ≤ Real.exp (-Jmin * τ/2) ^ R.card := by
  rw [cost, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hp := ht.pos
  have he := mul_le_mul hJ (time_lower ht h) (by positivity) (hj.trans hJ)
  linarith

end
end PolymerGas.Activity
