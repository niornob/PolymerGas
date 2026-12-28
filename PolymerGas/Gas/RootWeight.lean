import PolymerGas.Gas.SupportBound
import PolymerGas.Gas.Activities
import Mathlib.Analysis.SpecificLimits.Basic

/-! Count the nonzero labels on a rooted support, then sum the geometric tail. -/

namespace PolymerGas.Gas.Contact
open scoped Classical
noncomputable section

def growth (N Δ : ℕ) : ℝ := ((N-1 : ℕ) : ℝ) * max 1 (Real.exp 1 * Δ)

theorem growth_nonneg (N Δ : ℕ) : 0 ≤ growth N Δ :=
  mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left zero_le_one)

variable {I J : Type} [Fintype I] [DecidableEq I] {G : Contact I}
    {N : ℕ} [NeZero N] {A : Matrix J I (ZMod N)} {Δ : ℕ}

def occupied (x : G.Polymer A) : Finset I := Finset.univ.filter fun i => x.val i ≠ 0

omit [DecidableEq I] [NeZero N] in
theorem mem_occupied (x : G.Polymer A) (i : I) : i ∈ occupied x ↔ x.val i ≠ 0 := by
  simp [occupied]

theorem rooted_polymer_count (hd : G.DegreeLE Δ) (u : I) (n : ℕ) (hn : 1 ≤ n)
    (F : Finset (G.Polymer A)) (hf : ∀ a ∈ F, a.val u ≠ 0 ∧ (occupied a).card = n) :
    (F.card : ℝ) ≤ growth N Δ ^ n := by
  let L := {r : ZMod N // r ≠ 0}
  let S := G.RootSets u n
  let s : F → S := fun a => ⟨occupied a.val,
    G.rooted_support u a.val.val a.val.property.2.2 (hf a.val a.property).1,
    (hf a.val a.property).2⟩
  let encode : F → Σ t : S, ↥t.val → L := fun a =>
    ⟨s a, fun i => ⟨a.val.val i.val, (mem_occupied a.val i.val).mp i.property⟩⟩
  have inj : Function.Injective encode := by
    intro x y he
    have hs : occupied x.val = occupied y.val :=
      congrArg (fun z : Σ t : S, ↥t.val → L => z.1.val) he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases h : i ∈ occupied x.val
    · have h' := hs ▸ h
      let read := fun z : Σ t : S, ↥t.val → L =>
        if hi : i ∈ z.1.val then (z.2 ⟨i,hi⟩).val else 0
      have hh := congrArg read he
      simpa only [read, encode, s, dif_pos h, dif_pos h'] using hh
    · have h' : i ∉ occupied y.val := hs ▸ h
      simp only [mem_occupied, ne_eq, not_not] at h h'
      exact h.trans h'.symm
  have hl : Fintype.card L = N-1 := by
    simp [L, ne_eq]
  have hc : F.card ≤ Fintype.card S * (N-1)^n := by
    have he := Fintype.card_le_of_injective encode inj
    have hcard (t : S) : Fintype.card (↥t.val → L) = (N-1)^n := by
      rw [Fintype.card_fun, Fintype.card_coe, hl, t.property.2]
    simpa [Fintype.card_sigma, hcard] using he
  have hroot : (Fintype.card S : ℝ) ≤ max 1 (Real.exp 1 * Δ) ^ n := by
    refine (rooted_support_count G u hd n hn).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le n 1))
  calc
    _ ≤ (Fintype.card S : ℝ) * ((N-1 : ℕ) : ℝ) ^ n := by exact_mod_cast hc
    _ ≤ _ := by
      rw [growth, mul_pow, mul_comm (((N-1 : ℕ) : ℝ) ^ n)]
      exact mul_le_mul_of_nonneg_right hroot (by positivity)

theorem rooted_polymer_weight [Fintype (G.Polymer A)] (hd : G.DegreeLE Δ)
    (u : I) (r : ℕ) (hr : 1 ≤ r) (w : G.Polymer A → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hw : ∀ a, ‖w a‖ ≤ t ^ (occupied a).card) (hlt : growth N Δ * t < 1) :
    (∑ a : G.Polymer A with a.val u ≠ 0 ∧ r ≤ (occupied a).card, ‖w a‖) ≤
      (growth N Δ * t) ^ r / (1 - growth N Δ * t) := by
  let S := Finset.univ.filter fun a : G.Polymer A => a.val u ≠ 0 ∧ r ≤ (occupied a).card
  let k := fun a : G.Polymer A => (occupied a).card - r
  let q := growth N Δ * t
  have hq : 0 ≤ q := mul_nonneg (growth_nonneg _ _) ht
  have maps : ∀ a ∈ S, k a ∈ S.image k := fun a ha => Finset.mem_image_of_mem k ha
  change (∑ a ∈ S, ‖w a‖) ≤ q ^ r / (1 - q)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ j ∈ S.image k, q ^ r * q ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      let F := S.filter fun a => k a = j
      have hf (a) (ha : a ∈ F) : a.val u ≠ 0 ∧ (occupied a).card = r+j := by
        obtain ⟨hS, hj⟩ := Finset.mem_filter.mp ha
        obtain ⟨hu, hs⟩ := (Finset.mem_filter.mp hS).2
        unfold k at hj
        exact ⟨hu, by omega⟩
      rw [← pow_add, show q = growth N Δ * t from rfl, mul_pow]
      refine le_trans (Finset.sum_le_sum (s := F) (g := fun _ => t ^ (r+j)) ?_) ?_
      · intro a ha
        exact (hw a).trans_eq (congrArg (fun n => t ^ n) (hf a ha).2)
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (rooted_polymer_count hd u (r+j) (by omega) F hf)
          (pow_nonneg ht _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one hq hlt]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq hlt).sum_le_tsum _ (fun j _ => pow_nonneg hq j))
        (pow_nonneg hq r)

end
end PolymerGas.Gas.Contact
