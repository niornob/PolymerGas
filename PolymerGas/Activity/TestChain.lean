import PolymerGas.Activity.PairPhase

/-! A test chain need not bound. Evaluate its opposite-species phase
using only the filling of the small argument. Products over the members
then evaluate the phase against their total. -/

namespace PolymerGas.Activity
open Cubical Spacetime ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}

abbrev Test (N M D L : ℕ) [NeZero L] (p q : ℤ) :=
  Spacetime.Col (torus (ZMod N) D L) (p+1) M ⊕ Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M

abbrev Labels (T : TimeBlocks M m) (N D L : ℕ) [NeZero L] (p q : ℤ) :=
  Electric T N D L p ⊕ Magnetic T N D L q

def testSize (T : TimeBlocks M m) (a : Test N M D L p q) : ℝ :=
  match a with
  | .inl x => (roots (primalGrid (ZMod N) D L) T false x).card
  | .inr y => (roots (orientedGrid (ZMod N) D L) T true y).card

def exclude {X : Cellular (ZMod N)} {G : Grid X D L} {d : Bool}
    (x : Spacetime.Col X (p+1) M) (y : Small G T d p) : ℂ :=
  if (G.fineContact T d (p+1)).Apart x y.val then 1 else 0

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (x : Spacetime.Col (torus (ZMod N) D L) (p+1) M)
    (y : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M)

def testPhaseE (a : Electric T N D L p) :=
  stdAddChar (-(unpair h y ⬝ᵥ filling hp a))

def testPhaseM (a : Magnetic T N D L q) :=
  stdAddChar (-(unpair (p := p+1) (swap_degree h) (filling hq a) ⬝ᵥ x))

def multiplier (a : Test N M D L p q) : Labels T N D L p q → ℂ :=
  match a with
  | .inl u => Sum.elim (exclude u) (testPhaseM h hq u)
  | .inr v => Sum.elim (testPhaseE h hp v) (exclude v)

theorem multiplier_norm (a : Test N M D L p q) (i : Labels T N D L p q) :
    ‖multiplier h hp hq a i‖ ≤ 1 := by
  cases a <;> cases i <;> simp only [multiplier,Sum.elim_inl,Sum.elim_inr,
    testPhaseE,testPhaseM,AddChar.norm_apply,le_refl]
  all_goals unfold exclude; split <;> simp

omit [NeZero N] in
theorem exclude_reaches {X : Cellular (ZMod N)} {G : Grid X D L} {d : Bool}
    (u : Spacetime.Col X (p+1) M) (v : Small G T d p) (he : exclude u v ≠ 1) :
    Reaches (roots G T d u) (supp v) :=
  touch_reaches G T d (fun ha => he (if_pos ha))

theorem test_electric (a : Electric T N D L p) (he : testPhaseE h hp y a ≠ 1) :
    Reaches (roots (orientedGrid (ZMod N) D L) T true y) (supp a) := by
  obtain ⟨i,hi,hj⟩ := phase_hit (unpair h y) (filling hp a) he
  exact filling_hit hp a (y := y) (unpair_ne h y i hi) hj (crossing T h i).symm

theorem test_magnetic (a : Magnetic T N D L q) (he : testPhaseM h hq x a ≠ 1) :
    Reaches (roots (primalGrid (ZMod N) D L) T false x) (supp a) := by
  obtain ⟨i,hi,hj⟩ := phase_hit (unpair (p := p+1) (swap_degree h) (filling hq a)) x he
  exact filling_hit hq a (y := x) hj (unpair_ne (p := p+1) (swap_degree h)
    (filling hq a) i hi) (crossing T (swap_degree h) i)

end
end PolymerGas.Activity
