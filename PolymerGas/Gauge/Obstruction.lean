import PolymerGas.Gauge.Blocks
import PolymerGas.Gauge.ClosedSite
import PolymerGas.Gauge.Wilson

/-! A selected cell without any incident open plaquette obstructs a filling. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (b : ℕ)

def hitRate := 1 - Real.exp (-t) ^ b

include ht in
theorem hit_rate_range : 0 ≤ hitRate t b ∧ hitRate t b < 1 := by
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le he),
    sub_lt_self _ (pow_pos (Real.exp_pos _) _)⟩

include ht in
theorem block_miss {C : Type} (z : C → ZMod N) (U : Finset C) (hu : U.card ≤ b) :
    Real.exp (-t) ^ b ≤ ∏ c ∈ U, conditional t (z c) false ∧
    ∏ c ∈ U, conditional t (z c) false ≤ 1 := by
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  constructor
  · refine (pow_le_pow_of_le_one (Real.exp_pos _).le he hu).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun c _ => closed_min t ht (z c)
  · apply Finset.prod_le_one (fun _ _ => conditional_nonneg t ht _ _)
    intro c _
    have h := conditional_total t (z c)
    rw [Fintype.sum_bool] at h
    exact (le_add_of_nonneg_left (conditional_nonneg t ht (z c) true)).trans_eq h

variable [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (B : X.cell (p+1) → Finset (X.cell (p+1+1))) (S : Finset (X.cell (p+1)))
    (hd : (S : Set _).Pairwise fun i j => Disjoint (B i) (B j))
    (hb : ∀ i ∈ S, (B i).card ≤ b)

omit [NeZero N] in
include ht hd hb in
theorem field_hits (φ : X.Col (p+1)) :
    event (productLaw (fun c => conditional t (X.d (p+1) φ c))) (hits B S) ≤
      hitRate t b ^ S.card := by
  rw [hits_probability _ (fun c => conditional_total t _) B S hd, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro i hi
    exact sub_nonneg.mpr (block_miss t ht b (X.d (p+1) φ) (B i) (hb i hi)).2
  · intro i hi
    exact sub_le_sub_left (block_miss t ht b (X.d (p+1) φ) (B i) (hb i hi)).1 _

theorem event_given_field (E : OpenSet X p → Prop) :
    event (openLaw t X p) E =
      ∑ φ, law X p (fun _ => 1) t φ *
        event (productLaw (fun c => conditional t (X.d (p+1) φ c))) E := by
  have he (y : OpenSet X p) :
      (if E y then openLaw t X p y else 0) =
        ∑ φ, if E y then jointLaw t X p φ y else 0 := by
    by_cases h : E y <;> simp [h, open_marginal]
  simp only [event, he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  · exact given_field _ _ _ _ _
  · rw [mul_zero]

include ht hd hb in
theorem hit_bound : event (openLaw t X p) (hits B S) ≤ hitRate t b ^ S.card := by
  rw [event_given_field]
  calc
    _ ≤ ∑ φ, law X p (fun _ => 1) t φ * hitRate t b ^ S.card :=
      Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left
        (field_hits t ht b X p B S hd hb φ) (law_pos _ _ _ _ _).le
    _ = _ := by rw [← Finset.sum_mul, law_total, one_mul]

omit [NeZero N] in
theorem filling_hits (z : X.Col (p+1)) (hs : ∀ i ∈ S, z i ≠ 0)
    (hB : ∀ i c, X.bd (p+1) i c ≠ 0 → c ∈ B i)
    (y : OpenSet X p) (hy : fills X p z y) : hits B S y := by
  obtain ⟨v,rfl⟩ := hy
  intro i hi h
  apply hs i hi
  change (∑ c : OpenCells X p y, X.bd (p+1) i c.val * v c) = 0
  apply Finset.sum_eq_zero
  intro c _
  have hz : X.bd (p+1) i c.val = 0 := by
    by_contra hn
    exact Bool.noConfusion (c.property.symm.trans (h _ (hB i _ hn)))
  rw [hz, zero_mul]

include ht hd hb in
theorem obstruction (z : X.Col (p+1)) (hs : ∀ i ∈ S, z i ≠ 0)
    (hB : ∀ i c, X.bd (p+1) i c ≠ 0 → c ∈ B i) :
    event (openLaw t X p) (fills X p z) ≤ hitRate t b ^ S.card :=
  (event_le (open_nonneg _ _ _ ht) (filling_hits X p B S z hs hB)).trans
    (hit_bound t ht b X p B S hd hb)

end
end PolymerGas.Gauge
