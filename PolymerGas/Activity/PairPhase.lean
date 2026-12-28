import PolymerGas.Activity.LocalChain
import PolymerGas.Duality.PairedFilling
import PolymerGas.Fourier

/-! Local fillings on either side give the same physical pair factor by
Stokes. A nontrivial character forces an actual paired intersection. -/

namespace PolymerGas.Activity
open Cubical Duality Spacetime ZMod Matrix
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    (T : TimeBlocks M m) {p q : ℤ}

abbrev Electric (N D L : ℕ) [NeZero L] (p : ℤ) :=
  Small (primalGrid (ZMod N) D L) T false p

abbrev Magnetic (N D L : ℕ) [NeZero L] (q : ℤ) :=
  Small (orientedGrid (ZMod N) D L) T true q

def unpair (h : p+q+1 = D) (y : Spacetime.Col (dualGrid (ZMod N) D L) q M) :
    Spacetime.Col (torus (ZMod N) D L) p M :=
  (aligned (dual (ZMod N) D L) D M p q h).symm y

omit [NeZero m] [NeZero N] in
theorem unpair_ne (h : p+q+1 = D) (y : Spacetime.Col (dualGrid (ZMod N) D L) q M)
    (i : Spacetime.Cell (torus (ZMod N) D L) p M) (hi : unpair h y i ≠ 0) :
    y (alignedCell (dual (ZMod N) D L) D M p q h i) ≠ 0 := by
  have he := (aligned_ne (dual (ZMod N) D L) D M p q h (unpair h y) i).mpr hi
  rwa [unpair,LinearEquiv.apply_symm_apply] at he

variable {T} (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (x : Electric T N D L p) (y : Magnetic T N D L q)

theorem swap_degree {p q : ℤ} {D : ℕ} (h : p+1+1+(q+1)+1 = D) :
    p+1+(q+1+1)+1 = D := by omega

include h in
theorem unpair_filling :
    (product (torus (ZMod N) D L) M).d (p+1)
      (unpair (p := p+1) (swap_degree h) (filling hq y)) = unpair h y.val := by
  apply (aligned (dual (ZMod N) D L) D M (p+1+1) (q+1) h).injective
  change aligned _ _ _ _ _ h ((productDual (torus (ZMod N) D L) M).boundary (p+1)
    (unpair (p := p+1) (swap_degree h) (filling hq y))) = _
  rw [← aligned_boundary (dual (ZMod N) D L) D M (p+1) (q+1) (by omega)]
  simp only [unpair, LinearEquiv.apply_symm_apply, filling_boundary]

def pairPhase := stdAddChar (-(unpair h y.val ⬝ᵥ filling hp x))

theorem pairPhase_norm : ‖pairPhase h hp x y‖ = 1 := AddChar.norm_apply _ _

include hq in
theorem pairPhase_dual : pairPhase h hp x y =
    stdAddChar (-(unpair (p := p+1) (swap_degree h) (filling hq y) ⬝ᵥ x.val)) := by
  rw [pairPhase, ← unpair_filling h hq y, Cellular.stokes, filling_boundary]

theorem phase_hit {I : Type} [Fintype I] (u v : I → ZMod N)
    (he : stdAddChar (-(u ⬝ᵥ v)) ≠ 1) : ∃ i, u i ≠ 0 ∧ v i ≠ 0 := by
  by_contra! h
  have hz : u ⬝ᵥ v = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : u i = 0
    · rw [hi,zero_mul]
    · rw [h i hi,mul_zero]
  simp [hz] at he

theorem reaches_electric (he : pairPhase h hp x y ≠ 1) : Reaches (supp y) (supp x) := by
  obtain ⟨i,hi,hj⟩ := phase_hit (unpair h y.val) (filling hp x) he
  exact filling_hit hp x (y := y.val) (unpair_ne h y.val i hi) hj (crossing T h i).symm

include hq in
theorem reaches_magnetic (he : pairPhase h hp x y ≠ 1) : Reaches (supp x) (supp y) := by
  rw [pairPhase_dual h hp hq x y] at he
  obtain ⟨i,hi,hj⟩ := phase_hit (unpair (p := p+1) (swap_degree h) (filling hq y)) x.val he
  exact filling_hit hq y (y := x.val) hj (unpair_ne (p := p+1) (swap_degree h) (filling hq y) i hi)
    (crossing T (swap_degree h) i)

end
end PolymerGas.Activity
