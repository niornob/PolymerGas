import PolymerGas.Gauge.Extension

/-! Enlarging the set of open plaquettes can only enlarge the image of
open cycles in homology. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ)

theorem image_mono : Monotone (image X p) := by
  intro y y' h
  change LinearMap.range (inclusion X p y) ≤ LinearMap.range (inclusion X p y')
  intro a ha
  rcases ha with ⟨u, rfl⟩
  let w : OpenCells X p y' → ZMod N := fun c =>
    if hc : y c.val = true then u.val ⟨c.val, hc⟩ else 0
  have hext : extend X p y' w = extend X p y u.val := by
    funext c
    by_cases hc : y c = true
    · have hc' : y' c = true := by simpa using h c hc
      simp [extend, w, hc, hc']
    · by_cases hc' : y' c = true
      · simp [extend, w, hc, hc']
      · simp [extend, w, hc, hc']
  have hw : openBoundary X p y' w = 0 := by
    rw [← extend_boundary X p y' w, hext]
    rw [extend_boundary]
    exact u.property
  refine ⟨⟨w, hw⟩, ?_⟩
  change (X.presentation (p+1)).proj
      ⟨extend X p y' w, by
        change X.boundary (p+1) (extend X p y' w) = 0
        rw [extend_boundary]
        exact hw⟩ =
    (X.presentation (p+1)).proj
      ⟨extend X p y u.val, by
        change X.boundary (p+1) (extend X p y u.val) = 0
        rw [extend_boundary]
        exact u.property⟩
  congr 1
  exact Subtype.ext hext

theorem image_ne_bot_mono {y y' : OpenSet X p} (h : y ≤ y')
    (hy : image X p y ≠ ⊥) : image X p y' ≠ ⊥ := by
  intro hzero
  apply hy
  apply le_antisymm
  · simpa [hzero] using image_mono X p h
  · exact bot_le

theorem image_eq_top_mono {y y' : OpenSet X p} (h : y ≤ y')
    (hy : image X p y = ⊤) : image X p y' = ⊤ := by
  apply top_unique
  rw [← hy]
  exact image_mono X p h

theorem image_bot : image X p ⊥ = ⊥ := by
  haveI : IsEmpty (OpenCells X p ⊥) := ⟨fun c => by simpa using c.property⟩
  apply LinearMap.range_eq_bot.mpr
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv, map_zero]
  rfl

theorem image_top : image X p ⊤ = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro a
  obtain ⟨z,rfl⟩ := (X.presentation (p+1)).proj_surj a
  let v : OpenCells X p ⊤ → ZMod N := fun i => z.val i.val
  have he : extend X p ⊤ v = z.val := by
    funext i
    exact extend_at X p ⊤ v ⟨i,rfl⟩
  have hv : openBoundary X p ⊤ v = 0 := by
    rw [← extend_boundary, he]
    exact z.property
  refine ⟨⟨v,hv⟩, ?_⟩
  exact congrArg (X.presentation (p+1)).proj (Subtype.ext he)

end
end PolymerGas.Gauge
