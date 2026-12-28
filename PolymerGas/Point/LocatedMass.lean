import PolymerGas.Point.NearbyMass
import PolymerGas.Point.CrossRoot

/-! Only edges and faces of the test support enter the coefficient of the pure-face sum. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {a x : TorusField N D L}

def influence (a : TorusField N D L) (S₁ S₂ S₃ : ℝ) :=
  (((vertexCount a:ℝ) + linkCount a + tileCount a) * (S₁+S₃) +
    ((linkCount a:ℝ) + tileCount a) * S₂)

theorem locate_root {P : TorusField N D L → Prop} {s : Finset (TorusSite D L)}
    (h : ∃ i, AtRoot i x) (hl : Located a x) (hp : P x)
    (he : P x → testSites a x = s) :
    ∃ i ∈ s, ∃ j, AtRoot j x ∧ InReach (extent x) i j := by
  obtain ⟨i,hi,j,hj,hij⟩ := hl
  obtain ⟨_,hr⟩ := h
  exact ⟨i,he hp ▸ hi,j,⟨hr.legal,hr.connected,hj,rfl,rfl,rfl⟩,hij⟩

theorem located_mass {w : TorusField N D L → ℝ} {S₁ S₂ S₃ : ℝ}
    (h : MovingRoots (fun x => w x * locationFactor D (extent x)) S₁ S₂ S₃)
    (ha : ∃ r, AtRoot r a) (S : Finset (TorusField N D L)) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hr : ∀ x ∈ S, ∃ r, AtRoot r x) (hl : ∀ x ∈ S, Located a x) :
    (∑ x ∈ S, w x) ≤ rootCapacity D * influence a S₁ S₂ S₃ := by
  obtain ⟨r,ha⟩ := ha
  have hc := core_card (read_root ha)
  have hf := footprint_card (read_root ha)
  rw [← Finset.sum_filter_add_sum_filter_not S Pure]
  refine (add_le_add (nearby_mass h.1 (coreSites (profileOf a)) _
    (fun x hx => hw x (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).2) ?_)
    (nearby_mass h.2 (footprint (profileOf a)) _
      (fun x hx => hw x (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).2) ?_)).trans_eq ?_
  · intro x hx
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hx
    exact locate_root (P := Pure) (hr x hs) (hl x hs) hp (fun h => if_pos h)
  · intro x hx
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hx
    exact locate_root (P := fun x => ¬ Pure x) (hr x hs) (hl x hs) hp (fun h => if_neg h)
  · rw [hc,hf,influence]
    push_cast
    ring

end
end PolymerGas.Point
