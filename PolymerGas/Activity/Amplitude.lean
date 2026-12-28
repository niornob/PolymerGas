import PolymerGas.Activity.TotalPhase
import PolymerGas.Activity.Subsets

/-! The large-family amplitude enforces same-species compatibility and
the boundary condition on totals. Individual winding is allowed. -/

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

def contribution :=
  (∏ x ∈ S, z x) * (∏ y ∈ V, v y) * totalPhase h S V

def fullGas (T : TimeBlocks M m) :=
  ∑ r : Full (primalGrid (ZMod N) D L) T false p,
    ∑ u : Full (orientedGrid (ZMod N) D L) T true q, contribution h z v (roster r) (roster u)

def tests (T : TimeBlocks M m) (N D L : ℕ) [NeZero L] [NeZero N] (p q : ℤ) :=
  (large (primalGrid (ZMod N) D L) T false p).disjSum (large (orientedGrid (ZMod N) D L) T true q)

def amplitude (T : TimeBlocks M m) (U : Finset (Test N M D L p q)) :=
  if Good (Apart (primalGrid (ZMod N) D L) T false p) U.toLeft ∧
      Good (Apart (orientedGrid (ZMod N) D L) T true q) U.toRight then
    contribution h z v U.toLeft U.toRight
  else 0

omit [NeZero m] in
theorem amplitude_empty (T : TimeBlocks M m) : amplitude h z v T ∅ = 1 := by
  have hl : (∅ : Finset (Test N M D L p q)).toLeft = ∅ := by ext; simp
  have hr : (∅ : Finset (Test N M D L p q)).toRight = ∅ := by ext; simp
  rw [amplitude,hl,hr]
  simp [Good,contribution,totalPhase]
  exact neutral_zero _ _

omit [NeZero m] in
theorem amplitude_le (T : TimeBlocks M m) (U : Finset (Test N M D L p q)) :
    ‖amplitude h z v T U‖ ≤ ∏ i ∈ U, ‖Sum.elim z v i‖ := by
  unfold amplitude
  split
  · rw [contribution,norm_mul,norm_mul,norm_prod,norm_prod]
    refine le_trans (mul_le_of_le_one_right (by positivity) (neutral_norm _ _ _ _)) ?_
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := U),Finset.prod_disjSum]
    exact le_rfl
  · rw [norm_zero]
    positivity

end
end PolymerGas.Activity
