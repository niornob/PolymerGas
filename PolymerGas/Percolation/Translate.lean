import PolymerGas.Cubical.Boundary

namespace PolymerGas.Cubical

def shiftCell {d L : ℕ} (v : Vertex d L) (p : ℤ) :
    Cell d L p ≃ Cell d L p where
  toFun a := ⟨(a.val.1 + v, a.val.2), a.property⟩
  invFun a := ⟨(a.val.1 - v, a.val.2), a.property⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp [sub_eq_add_neg, add_comm]
    · rfl
  right_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp [sub_eq_add_neg, add_comm]
    · rfl

private theorem shiftCell_face {d L : ℕ} (v : Vertex d L) (p : ℤ)
    (b : Cell d L (p + 1)) (i : Fin d) (hi : i ∈ b.val.2) (t : ZMod L) :
    face (shiftCell v (p + 1) b).val i t =
      (shiftCell v p ⟨face b.val i t, face_degree b i hi t⟩).val := by
  apply Prod.ext
  · funext j
    simp [face, shiftCell, Pi.add_apply, add_left_comm, add_comm]
  · rfl

theorem shiftCell_entry {d L : ℕ} (R : Type) [CommRing R] (v : Vertex d L) (p : ℤ)
    (a : Cell d L p) (b : Cell d L (p + 1)) :
    entry R (shiftCell v p a).val (shiftCell v (p + 1) b).val = entry R a.val b.val := by
  unfold entry diff
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ b.val.2
  · rw [shiftCell_face v p b i hi 1, shiftCell_face v p b i hi 0]
    have h₁ :
        (shiftCell v p ⟨face b.val i 1, face_degree b i hi 1⟩).val =
          (shiftCell v p a).val ↔ face b.val i 1 = a.val := by
      constructor
      · intro h
        have hs : ⟨face b.val i 1, face_degree b i hi 1⟩ = a :=
          (shiftCell v p).injective (Subtype.ext h)
        exact congrArg Subtype.val hs
      · intro h
        exact congrArg Subtype.val (congrArg (shiftCell v p) (Subtype.ext h))
    have h₀ :
        (shiftCell v p ⟨face b.val i 0, face_degree b i hi 0⟩).val =
          (shiftCell v p a).val ↔ face b.val i 0 = a.val := by
      constructor
      · intro h
        have hs : ⟨face b.val i 0, face_degree b i hi 0⟩ = a :=
          (shiftCell v p).injective (Subtype.ext h)
        exact congrArg Subtype.val hs
      · intro h
        exact congrArg Subtype.val (congrArg (shiftCell v p) (Subtype.ext h))
    simp only [h₁, h₀]
    rfl
  · simp [coeff, hi, shiftCell]

end PolymerGas.Cubical
