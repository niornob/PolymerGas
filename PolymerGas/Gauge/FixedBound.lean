import PolymerGas.Gauge.Obstruction
import PolymerGas.Gauge.Incidence
import PolymerGas.Gauge.Packing
import PolymerGas.Cubical.Winding

/-! The finite obstruction bound for two fixed winding cycles. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section

def incidentCount (p : ℕ) := 2 * (p+3)
def discardCount (p : ℕ) := 1 + incidentCount p * (2*(p+1)+1)

variable {N d L : ℕ} [NeZero N] [NeZero L] (p : ℕ)
local notation "X" => torus (ZMod N) d L

def sitesOf (z : (X).Col (p+1)) : Finset (Cell d L (p+1)) :=
  Finset.univ.filter fun i => z i ≠ 0

def winds (z : (X).Col (p+1)) : Prop :=
  (X).boundary p z = 0 ∧ z ∉ LinearMap.range ((X).boundary (p+1))

theorem sites_lower (u : (X).Col (p+1)) (h : winds p u) :
    L ^ (p+1) ≤ (sitesOf p u).card := by
  let z : ((X).presentation p).Cycle := ⟨u,h.1⟩
  have hn : ((X).presentation p).proj z ≠ 0 := by
    intro he
    obtain ⟨b,hb⟩ := (((X).presentation p).proj_zero_iff z).mp he
    exact h.2 ⟨b,congrArg Subtype.val hb⟩
  simpa only [Int.toNat_natCast_add_one, sitesOf, z] using winding_support z hn

variable (u v : (torus (ZMod N) d L).Col (p+1)) (hu : winds p u) (hv : winds p v)
  (hs : Disjoint (sitesOf p u) (sitesOf p v))

include hu hv hs in
theorem pair_sites : 2 * L ^ (p+1) ≤ (sitesOf p (u-v)).card := by
  have he : sitesOf p u ∪ sitesOf p v ⊆ sitesOf p (u-v) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Pi.sub_apply, sub_ne_zero]
    intro h
    rcases Finset.mem_union.mp hi with h₁ | h₂
    · exact Finset.disjoint_left.mp hs h₁ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.mp h₁).2⟩)
    · exact Finset.disjoint_left.mp hs (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.symm ▸ (Finset.mem_filter.mp h₂).2⟩) h₂
  rw [two_mul]
  exact (Nat.add_le_add (sites_lower p u hu) (sites_lower p v hv)).trans
    ((Finset.card_union_of_disjoint hs).symm.le.trans (Finset.card_le_card he))

variable (hd : d = 2*(p+2)) (t : ℝ) (ht : 0 ≤ t)

include hd ht in
theorem packed_bound (z : (X).Col (p+1)) :
    ∃ m : ℕ, (sitesOf p z).card ≤ m * discardCount p ∧
      event (openLaw t (X) p) (fills (X) p z) ≤ hitRate t (incidentCount p) ^ m := by
  have he : ((d : ℤ)-(↑p+1)).toNat = p+3 := by omega
  have hf : ((p : ℤ)+1+1).toNat = p+2 := by omega
  have hb (a) (_ha : a ∈ sitesOf p z) :
      ((sitesOf p z).filter (conflict a)).card ≤ discardCount p := by
    have h := conflict_card (sitesOf p z) a
    rw [he,hf,show 2*(p+2)-1 = 2*(p+1)+1 by omega] at h
    exact h
  obtain ⟨S,hs',hp,hm⟩ := greedy_pack conflict (fun _ => Or.inl rfl)
    (fun _ _ h => by simpa only [conflict, eq_comm, disjoint_comm] using h)
    (sitesOf p z) (discardCount p) hb
  refine ⟨S.card,hm,obstruction t ht (incidentCount p) (X) p cofaces S ?_ ?_ z ?_ ?_⟩
  · intro i hi j hj hij
    exact of_not_not fun h => hp hi hj hij (.inr h)
  · intro i _
    exact (cofaces_card i).trans (by rw [he]; exact le_rfl)
  · intro i hi
    exact (Finset.mem_filter.mp (hs' hi)).2
  · intro i c hic
    exact (mem_cofaces i c).mpr (entry_face (R := ZMod N) hic)

include hu hv hs hd ht in
theorem fixed_wilson_bound :
    0 ≤ event (openLaw t (X) p) (fills (X) p (u-v)) ∧
    event (openLaw t (X) p) (fills (X) p (u-v)) ≤
      hitRate t (incidentCount p) ^ ((2 * (L : ℝ) ^ (p+1)) / discardCount p) := by
  obtain ⟨m,hm,hb⟩ := packed_bound p hd t ht (u-v)
  refine ⟨event_nonneg (open_nonneg _ _ _ ht) _, hb.trans ?_⟩
  have hr := hit_rate_range t ht (incidentCount p)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge' hr.1 hr.2.le (by positivity)
  have hp : 0 < (discardCount p : ℝ) := by unfold discardCount; positivity
  apply (div_le_iff₀ hp).mpr
  exact_mod_cast (pair_sites p u v hu hv hs).trans hm

end
end PolymerGas.Gauge
