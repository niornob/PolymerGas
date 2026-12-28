import PolymerGas.Thermal.SectorShift

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    {a : X.Col p} {b : X.Col (p+1+1)}

/-- Outside either image the entire joint projector vanishes. -/
theorem realized_sector (hn : syndrome X p a b ≠ 0) :
    (∃ j, starLabel X p j = a) ∧ (∃ u, X.d (p+1) u = b) := by
  constructor
  · by_contra! hh
    have he : electricOutcome X p a = 0 := by
      apply wave_ext
      intro j
      rw [electric_wave,if_neg (hh j),zero_mulVec]
    exact hn (by rw [syndrome,he,zero_mul])
  · by_contra! hh
    have hm : magneticOutcome X p b = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro u
      rw [magnetic_basis,if_neg (hh u),zero_mulVec]
    exact hn (by rw [syndrome,hm,mul_zero])

theorem repaired_code (P : SpatialPair X Y p s) (d e : X.Col (p+1))
    (hd : starLabel X p d = a) (he : X.d (p+1) e = b) (v : State X p) :
    pauliRepair X p d e *ᵥ (syndrome X p a b *ᵥ v) ∈ code X p := by
  apply (P.code_fixed _).mp
  rw [Matrix.mulVec_mulVec (syndrome X p a b *ᵥ v),
    syndrome_repair,zero_add,zero_add,hd,he]
  rw [← mulVec_mulVec, mulVec_mulVec v,P.syndrome_product,if_pos ⟨rfl,rfl⟩]

end
end PolymerGas.Thermal
