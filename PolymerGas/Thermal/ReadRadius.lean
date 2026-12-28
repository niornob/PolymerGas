import PolymerGas.Thermal.PhaseSupport
import PolymerGas.Activity.Span

namespace PolymerGas.Thermal
open Cubical Activity
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {X : Cellular (ZMod N)}

theorem readSupport_radius (G : Grid X D L) {p : ℤ} (t : ℕ)
    (v : X.Col (p+1+1)) {b : X.cell (p+1+1)}
    (hb : b ∈ readSupport G t v) :
    ∃ a ∈ sites v, ∀ j,
      Span (2*t+4) ((G.coord (p+1+1) a).val.1 j)
        ((G.coord (p+1+1) b).val.1 j) := by
  rcases Finset.mem_union.mp hb with hb | hb
  · exact ⟨b,hb,fun _ => Span.refl _ _⟩
  · obtain ⟨_, ⟨i, hi, hbi⟩⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, ha, hread⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨B, hw, hB, c, hc, hcontact⟩ := hread
    obtain ⟨d, hd, hdi⟩ := hcontact
    refine ⟨a, ha, fun j => ?_⟩
    have hbox : Span (2*t+2)
        ((G.coord (p+1+1) a).val.1 j) ((G.coord (p+1) c).val.1 j) := by
      exact (span_box hB hc j).mono (hw j).le
    have hci := span_near (face_step hd hdi j)
    have hib := span_near (face_step (IsFace.refl _) (G.faces (p+1) i b hbi) j)
    exact (hbox.trans hci).trans hib

end
end PolymerGas.Thermal
