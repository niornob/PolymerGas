import PolymerGas.Quantum.Weights

namespace PolymerGas.Point
open Quantum

theorem static_units {N : ℕ} [NeZero N] (e : ZMod N) (he : e * e = 1) (τ j : ℂ) (x : ZMod N) :
    Wpar τ j (e*x) = Wpar τ j x ∧ Vperp τ j (e*x) = Vperp τ j x := by
  have hdelta : delta (e * x) = delta x := by
    unfold delta
    by_cases hx : x = 0
    · subst x
      simp
    · have hne : e * x ≠ 0 := by
        intro h
        apply hx
        have hh := congrArg (fun z : ZMod N => e * z) h
        calc
          x = (e * e) * x := by rw [he]; simp
          _ = e * (e * x) := by rw [mul_assoc]
          _ = 0 := by simpa using hh
      simp [hx, hne]
  constructor
  · unfold Wpar
    rw [hdelta]
  · unfold Vperp
    rw [hdelta]

end PolymerGas.Point
