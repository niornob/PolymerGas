import PolymerGas.Fourier
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Character resolution for finite vector spaces over a prime residue field. -/

namespace PolymerGas.Gas
open ZMod AddChar
open scoped Classical
noncomputable section

def indicator {H : Type} (x q : H) : ℂ := if x = q then 1 else 0

variable (N : ℕ) [Fact N.Prime] {H K : Type}
  [AddCommGroup H] [Module (ZMod N) H] [AddCommGroup K] [Module (ZMod N) K]

def dualFintype (H : Type) [AddCommGroup H] [Module (ZMod N) H] [Finite H] :
    Fintype (Module.Dual (ZMod N) H) := by
  letI : Finite (Module.Dual (ZMod N) H) :=
    Finite.of_injective (fun f : Module.Dual (ZMod N) H => (f : H → ZMod N))
      (fun _ _ h => LinearMap.ext (congrFun h))
  exact Fintype.ofFinite _

variable [Fintype (Module.Dual (ZMod N) H)] [Fintype (Module.Dual (ZMod N) K)]

theorem dual_sum_zero (x : H) (hx : x ≠ 0) :
    ∑ l : Module.Dual (ZMod N) H, stdAddChar (l x) = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod N) hx
  have hn : stdAddChar (f x) ≠ 1 := by
    rw [← (stdAddChar (N := N)).map_zero_eq_one]
    exact fun he => hf (injective_stdAddChar he)
  have he := Equiv.sum_comp (Equiv.addLeft f) (fun l : Module.Dual (ZMod N) H =>
    stdAddChar (l x))
  have hs (l : Module.Dual (ZMod N) H) : (Equiv.addLeft f) l x = f x + l x := rfl
  simp_rw [hs, map_add_eq_mul, ← Finset.mul_sum] at he
  exact (mul_eq_zero.mp (show (stdAddChar (f x) - 1) *
    (∑ l : Module.Dual (ZMod N) H, stdAddChar (l x)) = 0 by
      rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem dual_filter (x q : H) : indicator x q =
    (Fintype.card (Module.Dual (ZMod N) H) : ℂ)⁻¹ *
      ∑ l : Module.Dual (ZMod N) H, stdAddChar (l (x-q)) := by
  by_cases h : x = q
  · have hn : (Fintype.card (Module.Dual (ZMod N) H) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [indicator, h, hn]
  · rw [dual_sum_zero N _ (sub_ne_zero.mpr h)]
    simp [indicator, h]

private theorem move_sum {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Pull both background characters outside the configuration sum. -/
theorem resolve_pair {S T : Type} [Fintype S] [Fintype T]
    (x : S → H) (y : T → K) (q : H) (r : K) (w : S → T → ℂ) :
    (∑ s, ∑ t, w s t * indicator (x s) q * indicator (y t) r) =
    ((Fintype.card (Module.Dual (ZMod N) H) : ℂ) *
      (Fintype.card (Module.Dual (ZMod N) K) : ℂ))⁻¹ *
      ∑ l : Module.Dual (ZMod N) H, ∑ k : Module.Dual (ZMod N) K,
        stdAddChar (-l q - k r) *
          ∑ s, ∑ t, w s t * stdAddChar (l (x s)) * stdAddChar (k (y t)) := by
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [move_sum]
    arg 2
    ext s
    rw [move_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [dual_filter N, dual_filter N]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  simp only [sub_eq_add_neg, map_add, map_neg, map_add_eq_mul, mul_inv_rev]
  ring

end
end PolymerGas.Gas
