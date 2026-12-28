import PolymerGas.Gauge.Coupling

/-! The open-set marginal counts cocycles on the selected plaquettes. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)
    (y : OpenSet X p)

abbrev OpenCells := {c // y c = true}

def restrictD : X.Col (p+1) →ₗ[ZMod N] (OpenCells X p y → ZMod N) where
  toFun φ c := X.d (p+1) φ c.val
  map_add' φ ψ := by funext c; simp
  map_smul' r φ := by funext c; simp

def flat := LinearMap.ker (restrictD X p y)

omit [NeZero N] in
theorem flat_iff (φ : X.Col (p+1)) :
    φ ∈ flat X p y ↔ ∀ c, y c = true → X.d (p+1) φ c = 0 := by
  rw [flat, LinearMap.mem_ker]
  exact ⟨fun h c hc => congrFun h ⟨c,hc⟩, fun h => funext fun c => h c.val c.property⟩

def bernoulli := ∏ c, if y c then openProb t else 1 - openProb t

omit [NeZero N] in
theorem raw_flat (φ : X.Col (p+1)) :
    jointRaw t X p φ y = if φ ∈ flat X p y then bernoulli t X p y else 0 := by
  unfold jointRaw
  split
  · next h =>
    apply Finset.prod_congr rfl
    intro c _
    by_cases hc : y c = true
    · simp [localWeight, hc, (flat_iff X p y φ).mp h c hc]
    · simp [localWeight, hc]
  · next h =>
    rw [flat_iff] at h
    push Not at h
    obtain ⟨c,hc,hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [localWeight,hc,hne])

def openLaw := (Nat.card (flat X p y) : ℝ) * (bernoulli t X p y / normalizer t X p)

theorem open_marginal : ∑ φ, jointLaw t X p φ y = openLaw t X p y := by
  have he (φ : X.Col (p+1)) : jointLaw t X p φ y =
      if φ ∈ flat X p y then bernoulli t X p y / normalizer t X p else 0 := by
    rw [jointLaw, raw_flat]
    split <;> simp
  simp only [he]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun φ => φ ∈ flat X p y)
    (by simp), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, openLaw,
    Nat.card_eq_fintype_card]

theorem open_total : ∑ y, openLaw t X p y = 1 := by
  simp only [← open_marginal]
  rw [Finset.sum_comm, joint_total]

theorem cocycle_uniform (φ : X.Col (p+1)) (h : φ ∈ flat X p y) :
    jointLaw t X p φ y = openLaw t X p y / Nat.card (flat X p y) := by
  have hn : (Nat.card (flat X p y) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(flat X p y))).ne'
  rw [jointLaw, raw_flat, if_pos h, openLaw, mul_div_cancel_left₀ _ hn]

omit [NeZero N] in
theorem bernoulli_count :
    bernoulli t X p y =
      openProb t ^ (Finset.univ.filter fun c => y c = true).card *
        (1 - openProb t) ^ (Finset.univ.filter fun c => y c ≠ true).card := by
  rw [bernoulli, Finset.prod_ite, Finset.prod_const, Finset.prod_const]

def conditional (x : ZMod N) (b : Bool) : ℝ :=
  if x = 0 then (if b then openProb t else 1 - openProb t)
  else if b then 0 else 1

omit [NeZero N] in
theorem conditional_factor (x : ZMod N) (b : Bool) :
    localWeight t x b =
      (Real.exp (-t) * Real.exp (t * if x = 0 then 1 else 0)) * conditional t x b := by
  by_cases hx : x = 0 <;> cases b <;>
    simp [localWeight, conditional, hx, openProb, ← Real.exp_add]

theorem given_field (φ : X.Col (p+1)) :
    jointLaw t X p φ y = law X p (fun _ => 1) t φ *
      ∏ c, conditional t (X.d (p+1) φ c) (y c) := by
  have hn : (∏ _c : X.cell (p+1+1), Real.exp (-t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => (Real.exp_pos _).ne'
  simp only [jointLaw, jointRaw, conditional_factor, Finset.prod_mul_distrib,
    normalizer, law, weight, one_mul, Finset.mul_sum, Real.exp_sum]
  rw [mul_div_right_comm, mul_div_mul_left _ _ hn]

end
end PolymerGas.Gauge
