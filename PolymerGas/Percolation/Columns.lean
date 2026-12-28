import PolymerGas.Gauge.OpenBoundary

namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

def boundaryColumn (c : OpenCells X p y) : X.Col (p+1) :=
  fun i => X.bd (p+1) i c.val

def columnSpace : Submodule (ZMod N) (X.Col (p+1)) :=
  Submodule.span (ZMod N) (Set.range (boundaryColumn X p y))

theorem openBoundary_single (c : OpenCells X p y) (a : ZMod N) :
    openBoundary X p y (Pi.single c a) = a • boundaryColumn X p y c := by
  ext i
  simp [openBoundary, boundaryColumn, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_comm]

theorem columnSpace_eq_range :
    columnSpace X p y = LinearMap.range (openBoundary X p y) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    refine ⟨Pi.single c (1 : ZMod N), ?_⟩
    rw [openBoundary_single, one_smul]
  · rintro z ⟨v, rfl⟩
    rw [columnSpace]
    have hv : (∑ c : OpenCells X p y, Pi.single c (v c)) = v := by
      ext c
      simp [Pi.single_apply]
    rw [← hv, map_sum]
    refine Submodule.sum_mem _ ?_
    intro c hc
    rw [openBoundary_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem columnSpace_eq_bot_of_isEmpty [IsEmpty (OpenCells X p y)] :
    columnSpace X p y = ⊥ := by
  rw [columnSpace_eq_range]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro v
  have hv : v = 0 := funext fun c => isEmptyElim c
  subst v
  simp

theorem columnSpace_mono : Monotone (columnSpace X p) := by
  intro a b h
  apply Submodule.span_mono
  rintro _ ⟨c,rfl⟩
  exact ⟨⟨c.val, by simpa using h c.val c.property⟩, rfl⟩

theorem columnSpace_sup (z : OpenSet X p) :
    columnSpace X p (y ⊔ z) = columnSpace X p y ⊔ columnSpace X p z := by
  apply le_antisymm _ (sup_le (columnSpace_mono X p le_sup_left)
    (columnSpace_mono X p le_sup_right))
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  have hc : y c.val = true ∨ z c.val = true := by
    have h := c.property
    change y c.val ⊔ z c.val = true at h
    cases hy : y c.val <;> cases hz : z c.val <;> simp_all
  rcases hc with hy | hz
  · exact Submodule.mem_sup_left (Submodule.subset_span
      (show _ ∈ Set.range (boundaryColumn X p y) from ⟨⟨c.val,hy⟩,rfl⟩))
  · exact Submodule.mem_sup_right (Submodule.subset_span
      (show _ ∈ Set.range (boundaryColumn X p z) from ⟨⟨c.val,hz⟩,rfl⟩))

end
end PolymerGas.Gauge
