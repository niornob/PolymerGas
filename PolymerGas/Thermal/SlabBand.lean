import PolymerGas.Thermal.TimeCover
import PolymerGas.Geometry.SliceBoundary

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m) (d : Bool)

theorem slab_span (i : ZMod M) :
    Span 1 (T.owner i) (T.owner (slabIndex d i)) ∧
    Span 1 (T.owner i) (T.owner (slabIndex d (i-1))) := by
  have h (j : ZMod M) : Span 1 (T.owner j) (T.owner (j+1)) := by
    apply span_near
    exact (T.owner_next j).imp_right Or.inl
  cases d
  · exact ⟨Span.refl _ _,by simpa [slabIndex] using (h (i-1)).symm⟩
  · exact ⟨h i,by simp only [slabIndex,if_true,sub_add_cancel]; exact Span.refl _ _⟩

variable {R : Type} [CommRing R] {X : Cellular R} {p : ℤ} {r : ℕ} {c : ZMod m}
    {z : Spacetime.Col X (p+1) M}

theorem boundary_band (hz : InBand T d r c z) :
    InBand T d (r+1) c ((product X M).boundary p z) := by
  rintro (⟨i,x⟩|⟨i,x⟩) hi
  · change hor X p ((product X M).boundary p z) i x ≠ 0 at hi
    change Span (r+1) c (T.owner i)
    by_contra hn
    have hu : hor X (p+1) z i = 0 := by
      funext v
      exact not_ne_iff.mp fun hv => hn ((hz (.inl (i,v)) hv).mono (by omega))
    have hv (j : ZMod M) (hj : Span 1 (T.owner i) (T.owner (slabIndex d j))) :
        vert X (p+1) z j = 0 := by
      funext v
      exact not_ne_iff.mp fun h => hn ((hz (.inr (j,v)) h).trans hj.symm)
    rw [boundary_hor,hu,hv _ (slab_span T d i).1,hv _ (slab_span T d i).2] at hi
    simp at hi
  · change vert X p ((product X M).boundary p z) i x ≠ 0 at hi
    by_contra hn
    have hv : vert X (p+1) z i = 0 := by
      funext v
      exact not_ne_iff.mp fun h => hn ((hz (.inr (i,v)) h).mono (by omega))
    rw [boundary_vert,hv] at hi
    simp at hi

end
end PolymerGas.Thermal
