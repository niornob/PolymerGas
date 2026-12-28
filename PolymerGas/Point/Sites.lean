import PolymerGas.Point.Clique

/-! The three kinds of occupied sites and the neighborhoods that must stay in one component. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N))

abbrev Site := X.cell 0 ⊕ X.cell ((0:ℤ)+1) ⊕ X.cell ((0:ℤ)+1+1)

def atEdge (b : X.cell ((0:ℤ)+1)) : Site X → Prop
  | .inl a => X.bd 0 a b ≠ 0
  | .inr (.inl e) => b = e
  | .inr (.inr _) => False

def atVertex (a : X.cell 0) : Site X → Prop
  | .inr (.inl b) => X.bd 0 a b ≠ 0
  | _ => False

def atCube (d : X.cell ((0:ℤ)+1+1+1)) : Site X → Prop
  | .inr (.inr c) => X.bd ((0:ℤ)+1+1) c d ≠ 0
  | _ => False

def atFace (c : X.cell ((0:ℤ)+1+1)) : Site X → Prop
  | .inl _ => False
  | .inr (.inl b) => X.bd ((0:ℤ)+1) b c ≠ 0
  | .inr (.inr z) => c = z

structure LocalGraph (G : Contact (Site X)) : Prop where
  shift : ∀ b, CliqueOn G (atEdge X b)
  boundary : ∀ a, CliqueOn G (atVertex X a)
  closed : ∀ d, CliqueOn G (atCube X d)
  face : ∀ c, CliqueOn G (atFace X c)

end
end PolymerGas.Point
