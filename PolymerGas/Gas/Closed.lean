import PolymerGas.Gas.Affine
import PolymerGas.Geometry.Linking

/-! Proposition 3.2. The two fixed classes and the canonical phase of their differences. -/

namespace PolymerGas.Gas
open Matrix ZMod
open scoped Classical
noncomputable section

variable {N : ℕ} {X : Cellular (ZMod N)} (Y : Dual X) (p : ℤ)
  (q : Y.Col (p+1+1)) (r : X.Col (p+1))

/-- The translates of the two boundary groups, in the original chain coordinates. -/
def magneticClass : Set (Y.Col (p+1+1)) :=
  {m | m - q ∈ LinearMap.range (Y.boundary (p+1))}

def electricClass (X : Cellular (ZMod N)) (p : ℤ) (r : X.Col (p+1)) : Set (X.Col (p+1)) :=
  {e | e - r ∈ LinearMap.range (X.boundary (p+1))}

def magneticDiff (m : magneticClass Y p q) : (Y.presentation p).B :=
  (Y.presentation p).bd.rangeRestrict (Classical.choose m.property)

def electricDiff (X : Cellular (ZMod N)) (p : ℤ) (r : X.Col (p+1))
    (e : electricClass X p r) : (X.presentation p).B :=
  (X.presentation p).bd.rangeRestrict (Classical.choose e.property)

theorem magneticDiff_val (m : magneticClass Y p q) :
    (magneticDiff Y p q m).val.val = m.val - q := Classical.choose_spec m.property

theorem electricDiff_val (e : electricClass X p r) :
    (electricDiff X p r e).val.val = e.val - r := Classical.choose_spec e.property

theorem magneticClass_iff (a : (Y.presentation p).Cycle) (m : Y.Col (p+1+1)) :
    m ∈ magneticClass Y p a.val ↔
      ∃ z : (Y.presentation p).Cycle, z.val = m ∧
        (Y.presentation p).proj z = (Y.presentation p).proj a := by
  constructor
  · intro hm
    let d := magneticDiff Y p a.val ⟨m, hm⟩
    refine ⟨d.val + a, ?_, ?_⟩
    · change (magneticDiff Y p a.val ⟨m, hm⟩).val.val + a.val = m
      rw [magneticDiff_val, sub_add_cancel]
    · rw [map_add, ((Y.presentation p).proj_zero_iff _).mpr d.property, zero_add]
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨t, ht⟩ := ((Y.presentation p).proj_zero_iff (z-a)).mp (by rw [map_sub, hz, sub_self])
    exact ⟨t, congrArg Subtype.val ht⟩

theorem electricClass_iff (a : (X.presentation p).Cycle) (e : X.Col (p+1)) :
    e ∈ electricClass X p a.val ↔
      ∃ z : (X.presentation p).Cycle, z.val = e ∧
        (X.presentation p).proj z = (X.presentation p).proj a := by
  constructor
  · intro he
    let d := electricDiff X p a.val ⟨e, he⟩
    refine ⟨d.val + a, ?_, ?_⟩
    · change (electricDiff X p a.val ⟨e, he⟩).val.val + a.val = e
      rw [electricDiff_val, sub_add_cancel]
    · rw [map_add, ((X.presentation p).proj_zero_iff _).mpr d.property, zero_add]
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨t, ht⟩ := ((X.presentation p).proj_zero_iff (z-a)).mp (by rw [map_sub, hz, sub_self])
    exact ⟨t, congrArg Subtype.val ht⟩

theorem magnetic_solvable (m : Y.Col (p+1+1)) :
    Y.vartheta (p+1+1) m - Y.vartheta (p+1+1) q ∈ LinearMap.range (X.d (p+1)) ↔
      m ∈ magneticClass Y p q := by
  rw [← map_sub]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(Y.vartheta (p+1)).symm x, (Y.vartheta (p+1+1)).injective ?_⟩
    rw [← Y.map_boundary, LinearEquiv.apply_symm_apply, hx]
  · rintro ⟨t, ht⟩
    exact ⟨Y.vartheta (p+1) t, by rw [Y.map_boundary, ht]⟩

variable [NeZero N]

/-- Use a dual filling of m − q. The electric argument e − r introduces the minus sign. -/
theorem Xi_linking (m : magneticClass Y p q) (e : electricClass X p r) :
    Xi (X.d (p+1)) (Y.vartheta (p+1+1) q) r (Y.vartheta (p+1+1) m.val) e.val =
      stdAddChar (-((Y.intersections p).canonical (magneticDiff Y p q m)
        (electricDiff X p r e))) * (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ) := by
  obtain ⟨t, ht⟩ := (magneticDiff Y p q m).property
  have hD : X.d (p+1) (Y.vartheta (p+1) t) =
      Y.vartheta (p+1+1) m.val - Y.vartheta (p+1+1) q := by
    rw [Y.map_boundary, ← map_sub, ← magneticDiff_val Y p q m]
    exact congrArg (Y.vartheta (p+1+1)) (congrArg Subtype.val ht)
  have he : r - e.val ∈ LinearMap.range (X.boundary (p+1)) := by
    simpa using (LinearMap.range (X.boundary (p+1))).neg_mem e.property
  rw [Xi_affine _ _ _ _ _ _ hD, flatSum_image _ _ (X.stokes (p+1)) _ he,
    (Y.intersections p).canonical_left _ _ t ht]
  change stdAddChar (_ ⬝ᵥ _) * _ =
    stdAddChar (-(Y.vartheta (p+1) t ⬝ᵥ (electricDiff X p r e).val.val)) * _
  rw [electricDiff_val, ← dotProduct_neg, neg_sub]

variable (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)

def normalized : ℂ :=
  partition (X.d (p+1)) W V (Y.vartheta (p+1+1) q) r /
    (prefactor W V * (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ))

/-- Proposition 3.2. For cycle backgrounds, magneticClass_iff and electricClass_iff
identify the two indexing sets with the prescribed homology classes. -/
theorem closed (hw : ∀ c, W c 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p q r W V =
      ∑ m : magneticClass Y p q, ∑ e : electricClass X p r,
        wtM W (Y.vartheta (p+1+1) m.val) * wtE V e.val *
          stdAddChar (-((Y.intersections p).canonical (magneticDiff Y p q m)
            (electricDiff X p r e))) := by
  have hk : (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [normalized, div_eq_iff (mul_ne_zero (prefactor_ne_zero W V hw hv) hk),
    dual_expansion Y (p+1) W V q r hw hv, mul_left_comm _ (prefactor W V)]
  congr 1
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr_set (magneticClass Y p q)
  · intro m hm
    apply Finset.sum_congr_set (electricClass X p r)
    · intro e he
      rw [Xi_linking Y p q r ⟨m, hm⟩ ⟨e, he⟩, ← mul_assoc]
    · intro e he
      rw [Xi_electric_zero _ _ (X.stokes (p+1)) _ _ _ _ he, mul_zero]
  · intro m hm
    have hn := mt (magnetic_solvable Y p q m).mp hm
    exact Finset.sum_eq_zero fun e _ => by rw [Xi_empty _ _ _ _ _ hn, mul_zero]

end
end PolymerGas.Gas
