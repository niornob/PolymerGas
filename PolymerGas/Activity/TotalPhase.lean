import PolymerGas.Activity.NeutralPhase
import PolymerGas.Activity.Exclusion
import PolymerGas.Activity.FamilyPhase

/-! Boundary representatives of the two small totals. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (S : Finset (Spacetime.Col (torus (ZMod N) D L) (p+1) M))
    (V : Finset (Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M))
    (s : Little (primalGrid (ZMod N) D L) T false p)
    (t : Little (orientedGrid (ZMod N) D L) T true q)

def totalPhase :=
  neutral (productDual (torus (ZMod N) D L) M) p (∑ y ∈ V, unpair h y) (∑ x ∈ S, x)

theorem primal_sum :
    (∑ i ∈ s.val, primalBd hp i).val.val = ∑ i ∈ s.val, i.val := by
  rw [Submodule.coe_sum]
  change ((∑ i ∈ s.val, (primalBd hp i).val : LinearMap.ker
    ((product (torus (ZMod N) D L) M).boundary p))).val = _
  rw [Submodule.coe_sum]
  simp only [primalBd_val]

theorem dual_sum :
    (∑ i ∈ t.val, dualBd h hq i).val.val = ∑ i ∈ t.val, unpair h i.val := by
  rw [Submodule.coe_sum]
  change ((∑ i ∈ t.val, (dualBd h hq i).val : LinearMap.ker
    ((productDual (torus (ZMod N) D L) M).boundary (p+1+1)))).val = _
  rw [Submodule.coe_sum]
  simp only [dualBd_val]

end
end PolymerGas.Activity
