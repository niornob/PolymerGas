import PolymerGas.Point.RootCount

/-! At period zero the coordinates are integers. Reduction modulo L retains the directions of every cube. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ} {p q : ℤ}

def reduceCube (L : ℕ) (c : Cube D 0) : Cube D L :=
  (fun j => Int.castRingHom (ZMod L) (c.1 j), c.2)

def reduceCell (L : ℕ) (a : Cell D 0 p) : Cell D L p :=
  ⟨reduceCube L a.val,a.property⟩

def reduceSite (L : ℕ) : TorusSite D 0 → TorusSite D L
  | .inl a => .inl (reduceCell L a)
  | .inr (.inl b) => .inr (.inl (reduceCell L b))
  | .inr (.inr c) => .inr (.inr (reduceCell L c))

abbrev Token (D L : ℕ) := TorusSite D L ⊕ Cube D L

def reduceToken (L : ℕ) : Token D 0 → Token D L
  | .inl i => .inl (reduceSite L i)
  | .inr w => .inr (reduceCube L w)

theorem reduce_cell_onto (a : Cell D L p) : ∃ b : Cell D 0 p, reduceCell L b = a := by
  refine ⟨⟨(fun j => ZMod.cast (a.val.1 j) (R := ℤ), a.val.2),a.property⟩,?_⟩
  exact Subtype.ext (Prod.ext (funext fun j => ZMod.intCast_zmod_cast (a.val.1 j)) rfl)

theorem reduce_site_onto (i : TorusSite D L) : ∃ j, reduceSite L j = i := by
  rcases i with a | b | c
  · obtain ⟨x,rfl⟩ := reduce_cell_onto a
    exact ⟨.inl x,rfl⟩
  · obtain ⟨x,rfl⟩ := reduce_cell_onto b
    exact ⟨.inr (.inl x),rfl⟩
  · obtain ⟨x,rfl⟩ := reduce_cell_onto c
    exact ⟨.inr (.inr x),rfl⟩

theorem reduce_partner (L : ℕ) (a : Cube D 0) :
    reduceCube L (partner a) = partner (reduceCube L a) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j ∈ a.2
  · simp only [reduceCube, partner, if_pos h]
  · simp only [reduceCube, partner, if_neg h]
    exact (map_sub (Int.castRingHom (ZMod L)) (a.1 j) 1).trans
      (congrArg (fun x => Int.castRingHom (ZMod L) (a.1 j) - x) (map_one (Int.castRingHom (ZMod L))))

theorem reduce_inverse (L : ℕ) (a : Cube D 0) :
    reduceCube L (inversePartner a) = inversePartner (reduceCube L a) := by
  rw [← inverse_partner (reduceCube L (inversePartner a)), ← reduce_partner, partner_inverse]

end
end PolymerGas.Point
