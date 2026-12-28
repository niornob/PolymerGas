import PolymerGas.Point.FluxCycle
import PolymerGas.Point.Profile

/-! Local primitives of flux and local surfaces for edge cycles on a periodic lattice. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L t : ℕ} [NeZero N] [NeZero L]

def SharedBox (t : ℕ) (a b : Cube D L) : Prop :=
  ∃ B : Box D L, (∀ j, (B j).width = 2*t+2) ∧ Inside B a ∧ Inside B b

theorem primitive_boxes (hd : 3 ≤ D) (hL : 2*t+2 < L) (σ : Tile D L → ZMod N)
    (hc : (torus (ZMod N) D L).d (0+1+1) σ = 0) (hn : (sites σ).card ≤ t) :
    ∃ w : Link D L → ZMod N, (torus (ZMod N) D L).d (0+1) w = σ ∧
      ∀ b, w b ≠ 0 → ∃ c, σ c ≠ 0 ∧ SharedBox t (partner c.val) (partner b.val) := by
  let q : ℤ := (D : ℤ) - 3
  have he : (0:ℤ)+1+1+(q+1) = D := by unfold q; omega
  have he' : (0:ℤ)+1+(q+1+1) = D := by omega
  have hp : 0 < q+1 := by unfold q; omega
  obtain ⟨y,hy,hbox⟩ := fill_pieces (orientedGrid (ZMod N) D L) hp hL (reverseCol he σ)
    (reverse_closed he σ hc) ((reverse_size he σ).trans_le hn)
  refine ⟨pullCol he' y,?_,?_⟩
  · rw [pull_boundary,hy]
    funext c
    exact reverse_at he σ c
  · intro b hb
    obtain ⟨i,hi,B,hB,hc',hb'⟩ := hbox (mate N he' b) hb
    obtain ⟨c,rfl⟩ := (mate N (L := L) he).surjective i
    rw [reverse_at] at hi
    exact ⟨c,hi,B,hB,hc',hb'⟩

theorem surface_boxes (hL : 2*t+2 < L) (ν : Link D L → ZMod N)
    (hc : (torus (ZMod N) D L).boundary 0 ν = 0) (hn : (sites ν).card ≤ t) :
    ∃ F : Tile D L → ZMod N, (torus (ZMod N) D L).boundary (0+1) F = ν ∧
      ∀ c, F c ≠ 0 → ∃ b, ν b ≠ 0 ∧ SharedBox t b.val c.val :=
  fill_pieces (primalGrid (ZMod N) D L) (p := 0) (by decide) hL ν hc hn

end
end PolymerGas.Point
