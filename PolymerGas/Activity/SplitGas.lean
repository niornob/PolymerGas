import PolymerGas.Activity.Amplitude
import PolymerGas.Activity.SplitSum

/-! Separate the two large subsets before summing over the small families. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (z : Spacetime.Col (torus (ZMod N) D L) (p+1) M → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M → ℂ)

variable (S : Finset (Spacetime.Col (torus (ZMod N) D L) (p+1) M))
    (V : Finset (Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M))
    (s : Little (primalGrid (ZMod N) D L) T false p)
    (t : Little (orientedGrid (ZMod N) D L) T true q)

def valid (T : TimeBlocks M m) :=
  if Good (Apart (primalGrid (ZMod N) D L) T false p) S then
    if Good (Apart (orientedGrid (ZMod N) D L) T true q) V then contribution h z v S V else 0
  else 0

set_option maxHeartbeats 600000 in
theorem split_gas (T : TimeBlocks M m) :
    fullGas h z v T =
      ∑ S ∈ (large (primalGrid (ZMod N) D L) T false p).powerset,
        ∑ V ∈ (large (orientedGrid (ZMod N) D L) T true q).powerset,
          ∑ s : Little (primalGrid (ZMod N) D L) T false p,
            ∑ t : Little (orientedGrid (ZMod N) D L) T true q,
              valid h z v (joined S s) (joined V t) T := by
  let G := primalGrid (ZMod N) D L
  let H := orientedGrid (ZMod N) D L
  let f := fun A => ∑ r : Full H T true q, contribution h z v A (roster r)
  refine (split_sum G T false p f).trans ?_
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold f
  rw [split_sum H T true q (contribution h z v (joined S s))]
  by_cases he : Good (Apart G T false p) (joined S s)
  · simp only [valid,G] at he ⊢
    simp only [if_pos he]
    rfl
  · simp only [valid,G] at he ⊢
    simp only [if_neg he,Finset.sum_const_zero]

end
end PolymerGas.Activity
