import PolymerGas.Thermal.Component

namespace PolymerGas.Thermal
open Cubical Gas
open scoped Classical

theorem short_decomposition {I J R : Type} [Fintype I] [CommRing R]
    {G : Contact I} {A : Matrix J I R} (loc : G.LocalRows A) (x : Contact.Cycle A)
    {t : ℕ} (h : ¬ HasComponent G (t + 1) x.val) (a : G.Polymer A)
    (ha : a ∈ (Contact.decompose loc x).val) : (sites a.val).card ≤ t := by
  obtain ⟨i, hi, he⟩ := (Contact.mem_decompose loc x a).mp ha
  have hsmall : ¬ t + 1 ≤ (sites (G.piece x.val i)).card := by
    intro hlarge
    exact h ⟨i, hi, hlarge⟩
  rw [← he]
  omega

end PolymerGas.Thermal
