import PolymerGas.Cubical.Boundary

namespace PolymerGas.Cubical

theorem no_negative_cell {d L : ℕ}
    (p : ℤ) (hp : p < 0) : IsEmpty (Cell d L p) := by
  refine ⟨fun c => ?_⟩
  have h := (degree_bounds c).1
  omega

theorem degree_zero_diff {d L : ℕ} [NeZero L] (R : Type) [CommRing R]
    (f : (torus R d L).Col (-1)) : (torus R d L).d (-1) f = 0 := by
  letI : IsEmpty ((torus R d L).cell (-1)) := no_negative_cell (-1) (by omega)
  funext c
  rw [Cellular.d_apply]
  apply Finset.sum_eq_zero
  intro b hb
  exact isEmptyElim b

theorem vertex_diff {d L : ℕ} (R : Type) [CommRing R]
    (f : Cube d L → R) (x : Vertex d L) : diff f (x, ∅) = 0 := by
  simp [diff, coeff]

end PolymerGas.Cubical
