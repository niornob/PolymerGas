import PolymerGas.Pressure.CutPressure
import PolymerGas.Pressure.Replicated

/-! A cut system and its full tiling have exactly the same reduced pressure
whenever the two scores split into identical copies. -/

namespace PolymerGas.Pressure
open Cubical Quantum
open scoped Classical
noncomputable section

variable {N d L l p : ℕ} [NeZero N] [NeZero L]
variable (u : HermitianData (torus (ZMod N) d L) p)
variable [NeZero l] (w : HermitianData (torus (ZMod N) d l) p)

def SplitScores {B : Type} [Fintype B]
    (e : B × (torus (ZMod N) d l).cell (p+1) ≃ (torus (ZMod N) d L).cell (p+1)) : Prop :=
  (∀ x, scoreZ u x = ∑ b, scoreZ w (splitConfig e N x b)) ∧
  (∀ j, scoreX u j = ∑ b, scoreX w (splitConfig e N j b))

theorem replicated_density {r : ℕ} (hd : p+1+(r+1) = d) {β : ℝ} (hb : 0 ≤ β)
    (hl : l ∣ L)
    (e : BoxIndex d L l × (torus (ZMod N) d l).cell (p+1) ≃ (torus (ZMod N) d L).cell (p+1))
    (h : SplitScores u w e) (M : ℕ) [NeZero M] :
    realDensity u β M = realDensity w β M := by
  let k := Fintype.card (BoxIndex d L l)
  have he : (k : ℝ) * (l:ℝ)^d = (L:ℝ)^d := by
    have hc : k = (L/l)^d := by simp [k]
    exact_mod_cast (show k*l^d = L^d by rw [hc,← mul_pow,Nat.div_mul_cancel hl])
  have hr := (positive_transfer w (Point.gridPair N d l p r hd) hb M).2
  have hw : perturbedTrace w β M = ↑(perturbedTrace w β M).re :=
    Complex.ext rfl hr
  have hx : (perturbedTrace u β M).re = (perturbedTrace w β M).re ^ k := by
    rw [replicated_transfer u w e h.1 h.2,hw,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]
  have hl' : 0 < (l:ℝ) := by exact_mod_cast NeZero.pos l
  have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  rw [realDensity,realDensity,hx,Real.log_pow,div_eq_div_iff (by positivity) (by positivity)]
  rw [← he]
  ring

end
end PolymerGas.Pressure
