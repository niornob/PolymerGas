import PolymerGas.Gas.Filter
import PolymerGas.Gas.Families

/-! Character factors for a bilinear extension of the boundary linking. -/

namespace PolymerGas.Gas
open ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {U V I J : Type}
  [AddCommGroup U] [Module (ZMod N) U] [AddCommGroup V] [Module (ZMod N) V]
  (L : U →ₗ[ZMod N] V →ₗ[ZMod N] ZMod N) (q : U) (r : V)
  (m : I → U) (e : J → V)

omit [NeZero N] in
theorem bilinear_difference (s : Finset I) (t : Finset J) :
    -(L ((∑ i ∈ s, m i) - q) ((∑ j ∈ t, e j) - r)) =
      -(∑ i ∈ s, ∑ j ∈ t, L (m i) (e j)) + (∑ i ∈ s, L (m i) r) +
        (∑ j ∈ t, L q (e j)) - L q r := by
  rw [map_sub L, LinearMap.sub_apply, map_sum L, LinearMap.sum_apply]
  simp only [map_sub, map_sum, Finset.sum_sub_distrib]
  abel

theorem char_sum (s : Finset I) (f : I → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, map_add_eq_mul, ih]

def activityM (l : U →ₗ[ZMod N] ZMod N) (w : I → ℂ) (i : I) :=
  w i * stdAddChar (l (m i) + L (m i) r)

def activityE (k : V →ₗ[ZMod N] ZMod N) (v : J → ℂ) (j : J) :=
  v j * stdAddChar (k (e j) + L q (e j))

def cross (i : I) (j : J) := stdAddChar (-(L (m i) (e j)))

theorem sector_factor (l : U →ₗ[ZMod N] ZMod N) (k : V →ₗ[ZMod N] ZMod N)
    (w : I → ℂ) (v : J → ℂ) (s : Finset I) (t : Finset J) :
    (∏ i ∈ s, w i) * (∏ j ∈ t, v j) *
        stdAddChar (-(L ((∑ i ∈ s, m i) - q) ((∑ j ∈ t, e j) - r))) *
        stdAddChar (l (∑ i ∈ s, m i)) * stdAddChar (k (∑ j ∈ t, e j)) =
      stdAddChar (-(L q r)) *
        ((∏ i ∈ s, activityM L r m l w i) * (∏ j ∈ t, activityE L q e k v j) *
          ∏ i ∈ s, ∏ j ∈ t, cross L m e i j) := by
  rw [bilinear_difference, sub_eq_add_neg]
  simp only [activityM, activityE, cross, map_sum, map_add_eq_mul, Finset.prod_mul_distrib,
    ← char_sum, ← Finset.sum_neg_distrib]
  ring

variable {A B : Presentation (ZMod N)} (P : Intersections A B)

/-- Only the agreement on boundaries is needed for reconstruction. -/
structure Link where
  form : A.Cycle →ₗ[ZMod N] B.Cycle →ₗ[ZMod N] ZMod N
  agrees : ∀ a : A.B, ∀ b : B.B, form a.val b.val = P.canonical a b

def linkOfChoices (u : A.Section) (v : B.Section) (a : A.Filling) (b : B.Filling)
    (c : A.H →ₗ[ZMod N] B.H →ₗ[ZMod N] ZMod N) : Link P :=
  ⟨P.extended a b u v c, P.extended_canonical a b u v c⟩

theorem link_exists {n : ℕ} [Fact n.Prime] {A B : Presentation (ZMod n)}
    (P : Intersections A B) : Nonempty (Link P) := by
  obtain ⟨⟨u⟩, ⟨a⟩⟩ := Presentation.choices A
  obtain ⟨⟨v⟩, ⟨b⟩⟩ := Presentation.choices B
  exact ⟨linkOfChoices P u v a b 0⟩

variable {X : Cellular (ZMod N)} (Y : Dual X) (p : ℤ)
  (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle)

theorem phase_indicator (F : Link (Y.intersections p))
    (x : (Y.presentation p).Cycle) (y : (X.presentation p).Cycle) :
    phase Y p a b x.val y.val =
      stdAddChar (-(F.form (x-a) (y-b))) *
        indicator ((Y.presentation p).proj x) ((Y.presentation p).proj a) *
        indicator ((X.presentation p).proj y) ((X.presentation p).proj b) := by
  have hm : x.val ∈ magneticClass Y p a.val ↔
      (Y.presentation p).proj x = (Y.presentation p).proj a := by
    rw [magneticClass_iff]
    exact ⟨fun ⟨z, hz, he⟩ => (Subtype.ext hz : z = x) ▸ he, fun h => ⟨x, rfl, h⟩⟩
  have he : y.val ∈ electricClass X p b.val ↔
      (X.presentation p).proj y = (X.presentation p).proj b := by
    rw [electricClass_iff]
    exact ⟨fun ⟨z, hz, hh⟩ => (Subtype.ext hz : z = y) ▸ hh, fun h => ⟨y, rfl, h⟩⟩
  by_cases hx : x.val ∈ magneticClass Y p a.val
  · by_cases hy : y.val ∈ electricClass X p b.val
    · have h1 : (magneticDiff Y p a.val ⟨x.val, hx⟩).val = x - a :=
        Subtype.ext (magneticDiff_val Y p _ _)
      have h2 : (electricDiff X p b.val ⟨y.val, hy⟩).val = y - b :=
        Subtype.ext (electricDiff_val p _ _)
      rw [phase, dif_pos hx, dif_pos hy, ← F.agrees, h1, h2]
      simp only [indicator, if_pos (hm.mp hx), if_pos (he.mp hy), mul_one]
    · simp only [phase, dif_pos hx, dif_neg hy, indicator, if_neg (mt he.mpr hy), mul_zero]
  · simp only [phase, dif_neg hx, indicator, if_neg (mt hm.mpr hx), mul_zero, zero_mul]

end
end PolymerGas.Gas
