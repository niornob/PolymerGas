import PolymerGas.Thermal.TorusTube
import PolymerGas.Thermal.ReadRadius
import PolymerGas.Thermal.ReadPair
import PolymerGas.Point.HitBox

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L k q : ℕ} [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ)
local notation "X" => torus (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)

theorem across_base (i j : ℤ) (he : j = D-i) (a : (X).cell i) :
    (Gauge.across N D L i j he a).val = partner a.val := by
  subst j
  rfl

theorem middle_span (a : (dualGrid (ZMod N) D L).cell ((q:ℤ)+1+1)) (j : Fin D) :
    Span 1 (((P).middle.symm a).val.1 j) (((H).coord ((q:ℤ)+1+1) a).val.1 j) := by
  obtain ⟨b,rfl⟩ := (P).middle.surjective a
  rw [Equiv.symm_apply_apply]
  have he : ((P).middle b).val = partner b.val :=
    across_base _ _ (by omega) b
  change Span 1 (b.val.1 j) (((P).middle b).val.1 j)
  rw [he]
  exact Point.partner_span b.val j

/-- Two endpoint displacements are needed when a dual check controls
a clock on the physical qudits. -/
theorem dual_read_radius (v : (X).Col (((k+1:ℕ):ℤ)+1)) :
    (readSupport (H) (p := q) t (v ∘ (P).middle.symm)).image (P).middle.symm ⊆
      tube (2*t+6) (sites v) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨a,ha,hd⟩ := readSupport_radius (H) (p := q) t _ hc
  refine mem_tube.mpr ⟨(P).middle.symm a,(mem_sites _).mpr ((mem_sites a).mp ha),?_⟩
  intro j
  exact (((middle_span h a j).trans (hd j)).trans (middle_span h c j).symm).mono (by omega)

end
end PolymerGas.Thermal
