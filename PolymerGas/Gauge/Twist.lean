import PolymerGas.Gauge.OpenLaw
import PolymerGas.Fibers

/-! A plaquette background contributes on an open set precisely when its
restriction can be cancelled by a field. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)
    (ξ : X.Col (p+1+1))

def shiftedZ := ∑ φ, weight X p (fun _ => 1) t (X.d (p+1) φ + ξ)

def shiftedRaw (φ : X.Col (p+1)) (y : OpenSet X p) : ℝ :=
  ∏ c, localWeight t ((X.d (p+1) φ + ξ) c) (y c)

def target (y : OpenSet X p) : OpenCells X p y → ZMod N := fun c => -ξ c.val

def solvable (y : OpenSet X p) : Prop :=
  target X p ξ y ∈ LinearMap.range (restrictD X p y)

omit [NeZero N] in
theorem shifted_fields (φ : X.Col (p+1)) :
    ∑ y, shiftedRaw t X p ξ φ y =
      (∏ _c : X.cell (p+1+1), Real.exp (-t)) *
        weight X p (fun _ => 1) t (X.d (p+1) φ + ξ) := by
  unfold shiftedRaw
  rw [← Fintype.prod_sum (fun c => localWeight t ((X.d (p+1) φ + ξ) c))]
  simp only [local_total, weight, one_mul, Finset.mul_sum, Real.exp_sum,
    Finset.prod_mul_distrib]

omit [NeZero N] in
theorem shifted_open (φ : X.Col (p+1)) (y : OpenSet X p) :
    shiftedRaw t X p ξ φ y =
      if restrictD X p y φ = target X p ξ y then bernoulli t X p y else 0 := by
  have he : restrictD X p y φ = target X p ξ y ↔
      ∀ c, y c = true → (X.d (p+1) φ + ξ) c = 0 := by
    constructor
    · intro h c hc
      exact add_eq_zero_iff_eq_neg.mpr (congrFun h ⟨c,hc⟩)
    · intro h
      exact funext fun c => add_eq_zero_iff_eq_neg.mp (h c.val c.property)
  unfold shiftedRaw
  split
  · next h =>
    apply Finset.prod_congr rfl
    intro c _
    by_cases hc : y c = true
    · simp only [localWeight, hc, he.mp h c hc, if_true]
    · simp [localWeight, hc]
  · next h =>
    rw [he] at h
    push Not at h
    obtain ⟨c,hc,hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp only [localWeight, hc,
      if_true, if_neg hne])

theorem shifted_marginal (y : OpenSet X p) :
    ∑ φ, shiftedRaw t X p ξ φ y / normalizer t X p =
      if solvable X p ξ y then openLaw t X p y else 0 := by
  let f := (restrictD X p y).toAddMonoidHom
  let b := target X p ξ y
  let a := bernoulli t X p y / normalizer t X p
  have he (φ : X.Col (p+1)) :
      shiftedRaw t X p ξ φ y / normalizer t X p = if f φ = b then a else 0 := by
    rw [shifted_open]
    change (if f φ = b then _ else _) / _ = _
    split <;> simp [a]
  simp only [he]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun φ => f φ = b) (by simp),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_fiber]
  by_cases h : b ∈ f.range
  · rw [if_pos h, if_pos (show solvable X p ξ y from h)]
    rfl
  · rw [if_neg h, if_neg (show ¬ solvable X p ξ y from h), Nat.cast_zero, zero_mul]

theorem twist_probability :
    shiftedZ t X p ξ / Z X p (fun _ => 1) t =
      ∑ y, if solvable X p ξ y then openLaw t X p y else 0 := by
  simp only [← shifted_marginal]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div, shifted_fields, ← Finset.mul_sum, normalizer, shiftedZ]
  exact (mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => (Real.exp_pos _).ne')).symm

end
end PolymerGas.Gauge
