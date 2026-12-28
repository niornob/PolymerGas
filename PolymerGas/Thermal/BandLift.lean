import PolymerGas.Activity.Span

/-! A short arc lifts uniquely after a lift of its centre is chosen.
The strict bound leaves a block of slack for incident cells. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {m M r : ℕ} (π : ZMod M →+* ZMod m) {x y z : ZMod M}

theorem project_span (h : Span r x y) : Span r (π x) (π y) := by
  obtain ⟨i,hi,hj,rfl⟩ := h
  exact ⟨i,hi,hj,by simp⟩

theorem project_inj (hr : r < m) (h : Span r x y) (he : π x = π y) : x = y := by
  obtain ⟨i,hi,hj,rfl⟩ := h
  have hz : (i : ZMod m) = 0 := by simpa using he.symm
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd i m).mp hz
  have h₀ : i = 0 := by
    rcases lt_trichotomy i 0 with hn|hn|hn
    · have := Int.le_of_dvd (show 0 < -i by omega) (dvd_neg.mpr hd)
      omega
    · exact hn
    · have := Int.le_of_dvd hn hd
      omega
  simp [h₀]

theorem lift_band (hr : 2*r < m) (x : ZMod M) (b : ZMod m) (hb : Span r (π x) b) :
    ∃! y, Span r x y ∧ π y = b := by
  obtain ⟨i,hi,hj,rfl⟩ := hb
  have hy : Span r x (x+i) := ⟨i,hi,hj,rfl⟩
  refine ⟨x+i,⟨hy,by simp⟩,?_⟩
  rintro z ⟨hz,he⟩
  exact project_inj π (by omega : r+r < m) (hz.symm.trans hy) (by simpa using he)

theorem nearby_iff (hr : 2*r+1 < m) (hy : Span r x y) (hz : Span r x z) :
    Nearby (π y) (π z) ↔ Nearby y z := by
  constructor
  · intro hh
    obtain ⟨i,hi,hj,he⟩ := span_near hh
    have hs : Span 1 y (y+i) := ⟨i,hi,hj,rfl⟩
    have hze : z = y+i :=
      project_inj π (by omega : r+(r+1) < m) (hz.symm.trans (hy.trans hs)) (by simpa using he)
    subst z
    have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl|rfl <;> simp [Nearby,sub_eq_add_neg]
  · rintro (h|h|h) <;> subst z <;> simp [Nearby]

end
end PolymerGas.Thermal
