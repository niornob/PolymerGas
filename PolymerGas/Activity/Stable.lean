import PolymerGas.Activity.Reconstruction
import PolymerGas.Activity.Control
import PolymerGas.Activity.LogSize

/-! The full normalized sum inherits the absolute logarithm and the volume bound. -/

namespace PolymerGas.Activity
open Cubical Spacetime Cluster
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

variable (z : Spacetime.Col (torus (ZMod N) D L) (p+1) M → ℂ)
    (v : Spacetime.Col (dualGrid (ZMod N) D L) (q+1) M → ℂ)

def Stable {I : Type} [Fintype I] (K : I → I → ℂ) (u : I → ℂ) (a : I → ℝ)
    (D L m : ℕ) (Z : ℂ) : Prop :=
  Bounds K u a D L m ∧ Z ≠ 0 ∧ ∃ R : ℂ,
    ‖R‖ ≤ errorBound D m L ∧ Summable (fun n => ‖logTerm R n‖) ∧
    HasSum (logTerm R) (Complex.log (1 + R)) ∧
    Complex.exp (clusterLog K u + Complex.log (1 + R)) = Z ∧
    ‖clusterLog K u + Complex.log (1 + R)‖ ≤ 2^(D+1)*(L:ℝ)^D*m + 1

set_option maxHeartbeats 600000 in
theorem controlled_gas {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D)
    (he : Control (primalGrid (ZMod N) D L) T false p z b)
    (hm : Control (orientedGrid (ZMod N) D L) T true q v b)
    (hl : errorBound D m L ≤ 1 / 2) (hq : 1 < q+1+1) :
    Stable (pairKernel h hp T N L) (smallWeights z v T) (Sum.elim siteSize siteSize)
      D L m (fullGas h z v T) := by
  let a := fun i : Electric T N D L p => z i.val
  let c := fun j : Magnetic T N D L q => v j.val
  have hs := suppression h hp hq a c hb ht he.1 hm.1
  have hu : ∑ i ∈ tests T N D L p q, ‖Sum.elim z v i‖ * Real.exp (testSize T i) ≤
      2 * largeCost D m L := by
    rw [tests,Finset.sum_disjSum,two_mul]
    exact add_le_add he.2 hm.2
  obtain ⟨hr,ha,hlog,_,hex,hn⟩ := projected_control h hp hq a c hb ht he.1 hm.1
    (tests T N D L p q) (Sum.elim z v) (amplitude h z v T)
    (fun U _ => amplitude_le h z v T U) (amplitude_empty h z v T) hu hl
  rw [full_projection h hp hq z v T]
  exact ⟨hs,hn,_,hr,ha,hlog,hex,hs.corrected_bound hr hl⟩

end
end PolymerGas.Activity
