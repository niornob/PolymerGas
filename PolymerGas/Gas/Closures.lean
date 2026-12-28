import PolymerGas.Gas.Components

/-! Geometric interpretation of contact. The incidences may cancel, but the
underlying closures still determine the same-species exclusion rule. -/

namespace PolymerGas.Gas.Contact

variable {I P J R : Type} (faces : I → Set P) (hne : ∀ i, (faces i).Nonempty)

/-- The union of the closures of all occupied cells. -/
def occupiedClosure [Zero R] (x : I → R) : Set P := {v | ∃ i, x i ≠ 0 ∧ v ∈ faces i}

theorem apart_iff_disjoint [Zero R] (x y : I → R) :
    (ofClosures faces hne).Apart x y ↔
      Disjoint (occupiedClosure faces x) (occupiedClosure faces y) := by
  rw [Set.disjoint_left]
  constructor
  · rintro h v ⟨i, hi, hvi⟩ ⟨j, hj, hvj⟩
    exact h i j hi hj ⟨v, hvi, hvj⟩
  · rintro h i j hi hj ⟨v, hvi, hvj⟩
    exact h ⟨i, hi, hvi⟩ ⟨j, hj, hvj⟩

/-- A common boundary face witnesses contact whenever both coefficients
are nonzero. No converse is needed, even for identified faces. -/
theorem localRows_of_faces [CommRing R] (A : Matrix J I R) (face : J → P)
    (inc : ∀ j i, A j i ≠ 0 → face j ∈ faces i) :
    (ofClosures faces hne).LocalRows A :=
  fun j i k hi hk => ⟨face j, inc j i hi, inc j k hk⟩

end PolymerGas.Gas.Contact
