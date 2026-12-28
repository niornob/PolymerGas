import PolymerGas.Geometry.Homology
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

namespace PolymerGas.Gauge

theorem prime_card {N : ℕ} [Fact N.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod N) V] [Finite V] : Nat.card V = N ^ Module.finrank (ZMod N) V := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod N) V
  letI : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod N) V) := Fintype.ofFinite _
  letI : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Module.card_fintype b, ZMod.card, Module.finrank_eq_card_basis b]

end PolymerGas.Gauge
