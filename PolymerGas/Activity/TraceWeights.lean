import PolymerGas.Activity.AllWeights

/-! The two trace identities restricted to small polymers. -/

namespace PolymerGas.Activity
open Cubical Quantum Gas Duality Spacetime
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D) (τ : ℝ)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (f g : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def traceE (x : Electric T N D L k) := rawTraceE τ J f x.val

def traceM (y : Magnetic T N D L q) := rawTraceM h τ K g y.val

theorem electricZ_eq (x : Electric T N D L k) :
    electricZ (fun _ => τ) (fun _ => τ) J f x = traceE τ J f x :=
  rawElectricZ_eq τ J f x.val

theorem magneticZ_eq (y : Magnetic T N D L q) :
    magneticZ h (fun _ => τ) (fun _ => τ) K g (k+2) y = traceM h τ K g y :=
  rawMagneticZ_eq h τ K g y.val

end
end PolymerGas.Activity
