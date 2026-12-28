import PolymerGas.Point.FluxPair
import PolymerGas.Point.LocalPieces

/-! Reindex a closed cochain on the dual grid without changing the support size. Pull a filling back to a primitive. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L] {p q : ℤ}

theorem reverse_closed (h : p+(q+1) = D) (x : (torus (ZMod N) D L).Col p)
    (hx : (torus (ZMod N) D L).d p x = 0) :
    (dualGrid (ZMod N) D L).boundary q (reverseCol h x) = 0 := by
  funext j
  obtain ⟨b,rfl⟩ := (mate N (L := L) (p := p+1) (q := q) (D := D) (by omega)).surjective j
  rw [reverse_boundary,hx]
  rfl

theorem reverse_size (h : p+q = D) (x : (torus (ZMod N) D L).Col p) :
    (sites (reverseCol h x)).card = (sites x).card := by
  simp only [sites,Finset.card_filter]
  symm
  apply Fintype.sum_equiv (mate N h)
  intro i
  by_cases hi : x i = 0 <;> simp [reverse_at,hi]

def pullCol (h : p+q = D) (y : (dualGrid (ZMod N) D L).Col q) :
    (torus (ZMod N) D L).Col p := fun a => y (mate N h a)

theorem pull_boundary (h : p+(q+1) = D) (y : (dualGrid (ZMod N) D L).Col (q+1)) :
    (torus (ZMod N) D L).d p (pullCol h y) =
      pullCol (p := p+1) (q := q) (D := D) (by omega) ((dualGrid (ZMod N) D L).boundary q y) := by
  have he : reverseCol h (pullCol h y) = y := by
    funext j
    rw [reverseCol,pullCol,Equiv.apply_symm_apply]
  funext b
  rw [← reverse_boundary h,he]
  rfl

end
end PolymerGas.Point
