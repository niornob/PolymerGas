import PolymerGas.Geometry.Dual

namespace PolymerGas.Cubical

theorem sum_skew {ι R : Type} [Fintype ι] [CommRing R]
    (f : ι → ι → R) (diag : ∀ i, f i i = 0)
    (skew : ∀ i j, f i j = -f j i) : ∑ i, ∑ j, f i j = 0 := by
  classical
  rw [← Fintype.sum_prod_type (f := fun p : ι × ι => f p.1 p.2)]
  apply Finset.sum_involution (s := Finset.univ)
    (g := fun p _ => (p.2, p.1))
    (f := fun p => f p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨i, j⟩
    change f i j + f j i = 0
    rw [skew i j]
    ring
  · intro p hp hne hfix
    rcases p with ⟨i, j⟩
    change (j, i) = (i, j) at hfix
    injection hfix with hji hij
    apply hne
    change f i j = 0
    subst j
    exact diag i
  · intro p hp
    simp
  · intro p hp
    rcases p with ⟨i, j⟩
    rfl

end PolymerGas.Cubical
