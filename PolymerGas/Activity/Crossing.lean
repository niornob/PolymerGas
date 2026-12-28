import PolymerGas.Activity.Span
import PolymerGas.Duality.Addresses

/-! A primal cell and its paired dual cell receive exactly the same block.
Spatial bases differ by zero or one in each coordinate. -/

namespace PolymerGas.Activity
open Cubical Duality
noncomputable section

variable {N D L M m : ℕ} [NeZero L] [NeZero M] (T : TimeBlocks M m)
    {p q : ℤ}

private theorem matching_space (i k : ℤ) (h : i = (D : ℤ)-k)
    (x : (torus (ZMod N) D L).cell i) :
    ((orientedGrid (ZMod N) D L).coord k (matching (dual (ZMod N) D L) D i k h x)).val =
      partner x.val := by
  subst i
  rfl

theorem crossing_space (h : p+q+1 = D) (x : Spacetime.Cell (torus (ZMod N) D L) p M) :
    space ((orientedGrid (ZMod N) D L).address T true
      (alignedCell (dual (ZMod N) D L) D M p q h x)) =
    partner (space ((primalGrid (ZMod N) D L).address T false x)) := by
  rcases x with ⟨i,c⟩|⟨i,a⟩
  · exact matching_space (p+1) q (by omega) c
  · exact matching_space p (q+1) (by omega) a

def Paired {a b : ℤ} (x : Site D L a m) (y : Site D L b m) :=
  block x = block y ∧ ∀ j, Span 1 ((space x).1 j) ((space y).1 j)

omit [NeZero L] in
theorem Paired.symm {x : Site D L p m} {y : Site D L q m} (h : Paired x y) :
    Paired y x := ⟨h.1.symm,fun j => (h.2 j).symm⟩

theorem crossing (h : p+q+1 = D) (x : Spacetime.Cell (torus (ZMod N) D L) p M) :
    Paired ((primalGrid (ZMod N) D L).address T false x)
      ((orientedGrid (ZMod N) D L).address T true (alignedCell (dual (ZMod N) D L) D M p q h x)) := by
  constructor
  · rw [aligned_block]
    cases x <;> rfl
  · intro j
    rw [crossing_space T h x]
    apply span_near
    simp only [partner]
    split
    · exact .inl rfl
    · exact .inr (.inr rfl)

end
end PolymerGas.Activity
