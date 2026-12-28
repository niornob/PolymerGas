import PolymerGas.Thermal.RefinedBlocks
import PolymerGas.Thermal.Durations

namespace PolymerGas.Thermal
open Cubical Activity
noncomputable section

variable {M m n : ℕ} [NeZero m]

theorem split_membership (h : m ≤ n+1) (b : ZMod m) :
    ((0 : ZMod (n+2)) ∈ slices (n+2) b ↔ b.val = 0) ∧
    ((1 : ZMod (n+2)) ∈ slices (n+2) b ↔ b.val = 0) := by
  have hm : m ≤ n+2 := by omega
  have h₀ := (slices_owner hm _ _).mp (first_pair h).1
  have h₁ := (slices_owner hm _ _).mp (first_pair h).2
  rw [slices_owner hm,slices_owner hm,h₀,h₁,ZMod.val_eq_zero]
  simp [eq_comm]

theorem refined_sums (h : m ≤ n+1) (b : ZMod m) (t : ℝ) :
    let j := if b.val = 0 then m-1 else b.val-1
    (∑ i ∈ slices (n+2) b, zTime t n i) = width (n+1) m j * t ∧
    (∑ i ∈ slices (n+2) b, xTime t n i) = width (n+1) m j * t := by
  intro j
  have hz (i : ZMod (n+2)) :
      zTime t n i = t - (if i = 0 then t/2 else 0) - (if i = 1 then t/2 else 0) := by
    haveI : Fact (1 < n+2) := ⟨by omega⟩
    by_cases h : i = 0
    · simp [h,zTime]
      ring
    simp [zTime,h]
    split <;> ring
  have hx (i : ZMod (n+2)) : xTime t n i = t - (if i = 0 then t else 0) := by
    unfold xTime
    split <;> simp
  have hw : width (n+2) m b.val = width (n+1) m j + if b.val = 0 then 1 else 0 :=
    refined_width h _ b.val_lt
  simp_rw [hz,hx,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,nsmul_eq_mul,slices_card,hw,Nat.cast_add,
    Finset.sum_ite_eq', (split_membership h b).1,(split_membership h b).2]
  split <;> constructor <;> push_cast <;> ring

theorem refined_durations {τ β : ℝ} (ht : 0 < τ) (hb : τ ≤ β)
    (hm : m = ⌊β/τ⌋₊) (h : m ≤ n+1) :
    Durations m (zTime (β/((n+1:ℕ):ℝ)) n) β τ ∧
    Durations m (xTime (β/((n+1:ℕ):ℝ)) n) β τ := by
  let t := β/((n+1:ℕ):ℝ)
  have hp := ht.trans_le hb
  have htotal : ((n:ℝ)+1)*t = β := by unfold t; push_cast; field_simp
  have hw (b : ZMod m) :
      let j := if b.val = 0 then m-1 else b.val-1
      τ/2 ≤ width (n+1) m j * t ∧ width (n+1) m j * t ≤ 2*τ := by
    intro j
    rw [hm]
    exact ⟨(block_duration ht hb (hm ▸ h) j).1,(block_duration ht hb (hm ▸ h) j).2.le⟩
  refine ⟨⟨by omega,ht,?_,(duration_totals t n).1.trans htotal,?_⟩,
    ⟨by omega,ht,?_,(duration_totals t n).2.trans htotal,?_⟩⟩
  · intro i
    unfold zTime
    split_ifs <;> positivity
  · intro b
    rw [(refined_sums h b t).1]
    exact hw b
  · intro i
    unfold xTime
    split <;> positivity
  · intro b
    rw [(refined_sums h b t).2]
    exact hw b

end
end PolymerGas.Thermal
