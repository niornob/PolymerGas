import PolymerGas.Percolation.Critical

/-! A single open coordinate sheet carries precisely one homology line. -/
namespace PolymerGas.Gauge
open Cubical Matrix
open scoped Classical
noncomputable section

variable {N d L : ℕ} [Fact N.Prime] [NeZero L] (p : ℕ)
local notation "R" => ZMod N
local notation "X" => torus R d L

def sheetOpen (N : ℕ) (S : Directions d (p+1+1)) (y : Vertex d L) :
    OpenSet (torus (ZMod N) d L) p := fun c => decide (∃ x, c = tile S y x)

variable (S : Directions d (p+1+1)) (y : Vertex d L)
local notation "Y" => sheetOpen p N S y

omit [Fact N.Prime] in
theorem sheet_mem_image :
    generator R S y ∈ image (X) p (Y) := by
  let u : OpenCells (X) p (Y) → R := fun c => sheet R S y c.val
  have he : extend (X) p (Y) u = sheet R S y := by
    funext c
    by_cases h : (Y) c = true
    · exact extend_at (X) p (Y) u ⟨c,h⟩
    · rw [extend_zero _ _ _ _ _ h, sheet]
      symm
      apply Finset.sum_eq_zero
      intro x _
      apply if_neg
      intro hc
      apply h
      simp only [sheetOpen, decide_eq_true_eq]
      exact ⟨x,hc⟩
  have hu : u ∈ LinearMap.ker (openBoundary (X) p (Y)) := by
    rw [LinearMap.mem_ker, ← extend_boundary, he]
    exact sheet_cycle R S y
  exact ⟨⟨u,hu⟩,congrArg ((X).presentation (p+1)).proj (Subtype.ext he)⟩

omit [Fact N.Prime] in
theorem sheet_other_period (T : Directions d (p+1+1)) (h : S ≠ T)
    (v : LinearMap.ker (openBoundary (X) p (Y))) :
    period R T (fun _ => -1) (inclusion (X) p (Y) v) = 0 := by
  let w : (X).Col (p+1+1) := fun c => probe R T.val (fun _ => -1) c.val
  let z : LinearMap.ker ((X).boundary (p+1)) :=
    ⟨extend (X) p (Y) v.val, by rw [LinearMap.mem_ker, extend_boundary]; exact v.property⟩
  change period R T _ (((X).presentation (p+1)).proj z) = _
  rw [period, evaluate_proj]
  change w ⬝ᵥ extend (X) p (Y) v.val = 0
  rw [dotProduct_comm, extend_dot]
  apply Finset.sum_eq_zero
  intro c _
  have hc := c.property
  simp only [sheetOpen, decide_eq_true_eq] at hc
  obtain ⟨x,hx⟩ := hc
  change v.val c * probe R T.val (fun _ => -1) c.val.val = 0
  rw [hx, probe, if_neg (fun he => h (Subtype.ext he.1)), mul_zero]

theorem sheet_image :
    image (X) p (Y) = Submodule.span R ({generator R S y} : Set (homology R d L (p+1))) := by
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem ..).mpr (sheet_mem_image p S y))
  rintro _ ⟨v,rfl⟩
  let z := inclusion (X) p (Y) v
  apply Submodule.mem_span_singleton.mpr
  refine ⟨period R S (fun _ => -1) z, ?_⟩
  apply periods_injective
  funext T
  change period R T (fun _ => -1) (period R S (fun _ => -1) z • generator R S y) = period R T (fun _ => -1) z
  rw [map_smul, period_generator]
  by_cases ht : S = T
  · subst T
    simp
  · rw [if_neg ht, smul_zero]
    exact (sheet_other_period p S y T ht v).symm

theorem sheet_dimension : imageDim (X) p (Y) = 1 := by
  rw [imageDim, sheet_image]
  apply finrank_span_singleton
  intro h
  have hh := period_generator R S S (fun _ => -1) y
  rw [h,map_zero,if_pos rfl] at hh
  exact zero_ne_one hh

end
end PolymerGas.Gauge
