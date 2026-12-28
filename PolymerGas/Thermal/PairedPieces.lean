import PolymerGas.Thermal.SheetCollar

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

theorem paired_pieces {I R : Type} [Fintype I] [AddCommGroup R]
    {B : Contact I} {x y z : I → R} (hy : B.Connected y) (hz : B.Connected z)
    (hd : Disjoint (collar B (sites y)) (collar B (sites z)))
    (hx : ∀ a ∈ collar B (sites y) ∪ collar B (sites z), x a = (y-z) a)
    {i j : I} (hi : y i ≠ 0) (hj : z j ≠ 0) :
    B.piece x i = y ∧ B.piece x j = -z ∧ ¬ B.Reach x i j := by
  have ha := collar_apart hd
  have h1 := forced_piece hy ha (x := x)
    (fun a h => hx a (Finset.mem_union_left _ h)) hi
  have hc : B.Connected (-z) := by
    intro a b h g
    apply Contact.reach_mono (hz a b (by simpa using h) (by simpa using g))
    intro c hh
    simpa using hh
  have hb : B.Apart (-z) (-y) := by
    intro a b h g he
    exact ha b a (by simpa using g) (by simpa using h) (B.symm he)
  have h2 : B.piece x j = -z := by
    apply isolated_piece hc (by simpa using hj) hb
    intro a b h he
    rw [hx b (Finset.mem_union_right _ ((mem_collar _ _ _).mpr
      ⟨a,(mem_sites _).mpr (by simpa using h),he⟩))]
    simp only [Pi.sub_apply,Pi.neg_apply]
    abel
  refine ⟨h1,h2,fun hr => ?_⟩
  have he := Contact.piece_eq hr
  rw [h1,h2] at he
  exact ha j j (by rw [he]; simpa using hj) hj (B.self j)

variable {N D L k : ℕ} [NeZero N] [NeZero L] [Nontrivial (ZMod N)]
    {p : ℤ}
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

theorem opposite_sheets (S : Directions D (p+1)) {j : Fin D} (hj : j ∉ S.val) (hl : 7 ≤ L)
    (x : (X).Col (p+1)) :
    let y := Cubical.sheet (ZMod N) S (0 : Vertex D L)
    let z := Cubical.sheet (ZMod N) S (Pi.single j (4 : ZMod L))
    let B := (G).touch (p+1)
    (∀ a ∈ collar B (sites y) ∪ collar B (sites z), x a = (y-z) a) →
      ∃ a b, B.piece x a = y ∧ B.piece x b = -z ∧ ¬ B.Reach x a b := by
  intro y z B hx
  obtain ⟨a,ha⟩ : ∃ a, y a ≠ 0 := sheet_nonempty _ _
  obtain ⟨b,hb⟩ : ∃ b, z b ≠ 0 := sheet_nonempty _ _
  exact ⟨a,b,paired_pieces (sheet_connected _ _) (sheet_connected _ _)
    (separated_sheets S hj hl) hx ha hb⟩

end
end PolymerGas.Thermal
