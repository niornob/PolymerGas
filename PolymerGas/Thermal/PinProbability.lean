import PolymerGas.Thermal.WindingPin
import PolymerGas.Thermal.OutsideTrace
import PolymerGas.Thermal.Probability

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
open scoped ComplexOrder

variable {N p s : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} (P : SpatialPair X Y p s)
    (E : Set (X.Col p × X.Col (p+1+1)))

include P in
theorem subprojector_trace {Q ρ : Op N (X.cell (p+1))} (ha : Qᴴ = Q) (hi : Q * Q = Q)
    (he : event X p E * Q = Q) (hρ : ρ.PosSemidef) :
    (trace (Q * ρ)).re ≤ probability X p E ρ := by
  have he' : Q * event X p E = Q := by
    have hh := congrArg Matrix.conjTranspose he
    rwa [conjTranspose_mul,ha,event_adjoint P] at hh
  let R := event X p E - Q
  have hr : Rᴴ = R := by unfold R; rw [conjTranspose_sub,event_adjoint P,ha]
  have hi' : R * R = R := by
    unfold R
    rw [sub_mul,mul_sub,mul_sub,event_mul P,Set.inter_self,he,he',hi,sub_self,sub_zero]
  have ht := (hρ.mul_mul_conjTranspose_same R).trace_nonneg
  rw [hr,trace_mul_cycle,hi'] at ht
  unfold R at ht
  rw [sub_mul,trace_sub] at ht
  exact sub_nonneg.mp (Complex.nonneg_iff.mp ht).1

include P in
theorem pin_probability {U : Finset (X.cell (p+1))} {v : (U → ZMod N) → ℂ}
    (hv : star v ⬝ᵥ v = 1)
    (he : event X p E * localPin (quditSplit N U) v = localPin (quditSplit N U) v)
    {ρ : Op N (X.cell (p+1))} (hρ : ρ.PosSemidef) :
    (trace (localPin (quditSplit N U) v * ρ)).re ≤ probability X p E ρ :=
  subprojector_trace P E (localPin_adjoint _ _) (localPin_idem _ _ hv) he hρ

include P in
/-- With the incident terms removed, a fixed normalized local vector
accounts for one full copy of the outside trace. -/
theorem outside_probability {U : Finset (X.cell (p+1))} {v : (U → ZMod N) → ℂ}
    (hv : star v ⬝ᵥ v = 1)
    (he : event X p E * localPin (quditSplit N U) v = localPin (quditSplit N U) v)
    (T : Op N {i // i ∉ U}) (hρ : (outsideLift (quditSplit N U) T).PosSemidef) :
    (trace (outsideLift (quditSplit N U) T)).re ≤
      (N:ℝ)^U.card * probability X p E (outsideLift (quditSplit N U) T) := by
  have ht := congrArg Complex.re (pin_factor U v hv T)
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul] at ht
  exact ht.symm.trans_le (mul_le_mul_of_nonneg_left (pin_probability P E hv he hρ)
    (by positivity))

end
end PolymerGas.Thermal
