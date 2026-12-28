import PolymerGas.Cubical.Closure

namespace PolymerGas.Cubical

theorem face_step {d L : ℕ} {a b c : Cube d L}
    (ha : IsFace c a) (hb : IsFace c b) (j : Fin d) :
    b.1 j = a.1 j ∨ b.1 j = a.1 j + 1 ∨ b.1 j = a.1 j - 1 := by
  rcases ha.2 j with hca | ⟨_, _, hca⟩ <;>
    rcases hb.2 j with hcb | ⟨_, _, hcb⟩
  · exact Or.inl (hcb.symm.trans hca)
  · right
    right
    calc
      b.1 j = c.1 j - 1 := by rw [hcb]; simp
      _ = a.1 j - 1 := by rw [hca]
  · right
    left
    calc
      b.1 j = c.1 j := hcb.symm
      _ = a.1 j + 1 := hca
  · have he : b.1 j + 1 = a.1 j + 1 := hcb.symm.trans hca
    exact Or.inl (add_right_cancel he)

theorem contact_step {d L : ℕ} {p : ℤ} {a b : Cell d L p}
    (h : (contact d L p).meet a b) (j : Fin d) :
    b.val.1 j = a.val.1 j ∨ b.val.1 j = a.val.1 j + 1 ∨
      b.val.1 j = a.val.1 j - 1 := by
  rcases h with ⟨c, ha, hb⟩
  exact face_step ha hb j

end PolymerGas.Cubical
