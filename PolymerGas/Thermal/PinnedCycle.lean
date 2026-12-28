import PolymerGas.Thermal.SpatialWinding
import PolymerGas.Thermal.Collar
import PolymerGas.Thermal.IsolatedPiece

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {I R : Type} {N : ℕ} {X : Cellular (ZMod N)} {p : ℤ}

/-- Data to prescribe just a subset of the measured labels. Realizability
is expressed by a filling of one complete assignment of these labels. -/
structure Prescription (X : Cellular (ZMod N)) (p : ℤ) (G : Contact (X.cell (p+1))) where
  checks : Finset (X.cell (p+1))
  fill : X.Col (p+1+1)
  forces : ∀ z, (∀ i ∈ checks, z i = X.boundary (p+1) fill i) → Winds X p G z

variable [Fintype I] {G : Contact I}

theorem collar_apart [Zero R] {x y : I → R}
    (hd : Disjoint (collar G (sites x)) (collar G (sites y))) : G.Apart x y := by
  intro i j hi hj he
  refine (Finset.disjoint_left.mp hd) (a := j) ?_ ?_
  · exact (mem_collar _ _ _).mpr ⟨i,(mem_sites _).mpr hi,he⟩
  · exact (mem_collar _ _ _).mpr ⟨j,(mem_sites _).mpr hj,G.self j⟩

theorem forced_piece [AddCommGroup R] {x y z : I → R}
    (hc : G.Connected y) (ha : G.Apart y z)
    (hx : ∀ i ∈ collar G (sites y), x i = (y-z) i) {i} (hi : y i ≠ 0) :
    G.piece x i = y :=
  isolated_piece hc hi ha (fun j k hj he => hx k
    ((mem_collar G _ k).mpr ⟨j,(mem_sites _).mpr hj,he⟩))

theorem forced_winding {H : Contact (X.cell (p+1))} {x y z : X.Col (p+1)}
    (hy : X.boundary p y = 0) (hn : ¬ ∃ f, X.boundary (p+1) f = y)
    (hc : H.Connected y) (ha : H.Apart y z)
    (hx : ∀ i ∈ collar H (sites y), x i = (y-z) i) : Winds X p H x := by
  have hne : y ≠ 0 := fun he => hn ⟨0,by rw [map_zero,he]⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he := forced_piece hc ha hx hi
  refine ⟨i,?_,by rw [he]; exact hy,by rw [he]; exact hn⟩
  rwa [← H.piece_self x i,he]

end
end PolymerGas.Thermal
