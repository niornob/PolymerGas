import PolymerGas.Gauge.Measure
import PolymerGas.Fibers
import PolymerGas.Cubical.ProductWeight

/-! Allowed defect labels and the constant cost per occupied cell. -/
namespace PolymerGas.Gauge
open Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℝ) (K : X.cell (p+1+1) → ℝ) (β : ℝ)

/-- The probability of a specified magnetic syndrome. -/
def defectLaw (b : X.Col (p+1+1)) : ℝ :=
  if b ∈ LinearMap.range (X.d (p+1)) then
    Nat.card (LinearMap.ker (X.d (p+1))) * (weight X p K β b / Z X p K β)
  else 0

theorem fiber_law (b : X.Col (p+1+1)) :
    (∑ φ, if X.d (p+1) φ = b then law X p K β φ else 0) = defectLaw X p K β b := by
  let f := (X.d (p+1)).toAddMonoidHom
  have he : (∑ φ, if X.d (p+1) φ = b then law X p K β φ else 0) =
      ∑ φ : {φ // f φ = b}, law X p K β φ.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp [f]) _
  rw [he]
  have hs (φ : {φ // f φ = b}) : law X p K β φ.val = weight X p K β b / Z X p K β :=
    congrArg (fun w => weight X p K β w / Z X p K β) φ.property
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [card_fiber, defectLaw]
  by_cases hb : b ∈ f.range
  · rw [if_pos hb, if_pos (show b ∈ LinearMap.range (X.d (p+1)) from hb)]
    rfl
  · rw [if_neg hb, if_neg (show b ∉ LinearMap.range (X.d (p+1)) from hb), Nat.cast_zero, zero_mul]

theorem magnetic_defects (b : X.Col (p+1+1)) :
    reading β (H X p J K) (magneticOutcome X p b) = (defectLaw X p K β b : ℂ) := by
  rw [magnetic_law, fiber_law]

theorem electric_defects {Y : Cellular (ZMod N)} {s : ℕ} (P : SpatialPair X Y p s)
    (a : X.Col p) :
    reading β (H X p J K) (electricOutcome X p a) =
      (defectLaw Y s (J ∘ P.lower.symm) β (a ∘ P.lower.symm) : ℂ) := by
  rw [H, energy, P.electric_measurement]
  have he : P.dualEnergy (fun i => (J i : ℂ)) (fun i => (K i : ℂ)) 0 0 =
      H Y s (K ∘ P.upper.symm) (J ∘ P.lower.symm) := rfl
  rw [he, magnetic_defects]

omit [NeZero N] in
theorem uniform_weight (k : ℝ) (b : X.Col (p+1+1)) :
    weight X p (fun _ => k) β b =
      Real.exp (β * k * Fintype.card (X.cell (p+1+1))) *
        Real.exp (-β * k * Cubical.mass b) := by
  have he (c : X.cell (p+1+1)) :
      k * (if b c = 0 then 1 else 0) = k - k * ((if b c ≠ 0 then 1 else 0 : ℕ) : ℝ) := by
    by_cases h : b c = 0 <;> simp [h]
  rw [weight, ← Real.exp_add, Cubical.mass, Nat.cast_sum]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  congr 1
  ring

theorem defect_pos (b : X.Col (p+1+1)) :
    0 < defectLaw X p K β b ↔ b ∈ LinearMap.range (X.d (p+1)) := by
  rw [defectLaw]
  split
  · next hb =>
    have hk : 0 < Nat.card (LinearMap.ker (X.d (p+1))) := Nat.card_pos
    exact iff_of_true (mul_pos (by exact_mod_cast hk) (div_pos (Real.exp_pos _) (Z_pos _ _ _ _))) hb
  · next hb => simp [hb]

theorem magnetic_allowed (Y : Dual X) (b : Y.Col (p+1+1)) :
    0 < defectLaw X p K β (Y.vartheta (p+1+1) b) ↔
      b ∈ LinearMap.range (Y.boundary (p+1)) := by
  rw [defect_pos]
  constructor
  · rintro ⟨φ,h⟩
    obtain ⟨v,rfl⟩ := (Y.vartheta (p+1)).surjective φ
    rw [Y.map_boundary] at h
    exact ⟨v,(Y.vartheta _).injective h⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,Y.map_boundary _ v⟩

theorem electric_allowed {Y : Cellular (ZMod N)} {s : ℕ} (P : SpatialPair X Y p s)
    (a : X.Col p) :
    0 < defectLaw Y s (J ∘ P.lower.symm) β (a ∘ P.lower.symm) ↔
      a ∈ LinearMap.range (X.boundary p) := by
  rw [defect_pos]
  have hd (u : Y.Col (s+1)) (i : X.cell p) :
      Y.d (s+1) u (P.lower i) = X.boundary p (u ∘ P.middle) i := by
    rw [Cellular.d_apply, Cellular.boundary_apply]
    symm
    apply Fintype.sum_equiv P.middle
    intro b
    rw [P.lower_inc]
    rfl
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u ∘ P.middle, ?_⟩
    funext i
    rw [← hd, h, Function.comp_apply, Equiv.symm_apply_apply]
  · rintro ⟨v,rfl⟩
    refine ⟨v ∘ P.middle.symm, ?_⟩
    funext j
    obtain ⟨i,rfl⟩ := P.lower.surjective j
    rw [hd]
    simp [Function.comp_def]

end
end PolymerGas.Gauge
