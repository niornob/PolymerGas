import PolymerGas.Pressure.LieProduct
import Mathlib.Topology.ContinuousMap.Compact

/-! The Lie product limit is uniform for a continuous family on a compact parameter space. -/

namespace PolymerGas.Pressure
open Filter Topology NormedSpace
noncomputable section

variable {E S : Type} [NormedRing E] [NormOneClass E] [NormedAlgebra ℝ E]
    [CompleteSpace E] [TopologicalSpace S] [CompactSpace S]

omit [NormOneClass E] in
theorem exp_eval (a : C(S,E)) (s : S) : exp a s = exp (a s) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  let ev : C(S,E) →+* E :=
    { toFun := fun f => f s
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact map_exp ev (show Continuous (fun f : C(S,E) => f s) from continuous_eval_const s) a

theorem uniform_lie [Nonempty S] (x y : S → E) (hx : Continuous x) (hy : Continuous y) :
    TendstoUniformly (fun (n : ℕ) s => (exp ((n:ℝ)⁻¹ • x s) * exp ((n:ℝ)⁻¹ • y s))^n)
      (fun s => exp (x s + y s)) atTop := by
  have ht := ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (lie_product (⟨x,hx⟩ : C(S,E)) ⟨y,hy⟩)
  have he : ⇑(exp ((⟨x,hx⟩ : C(S,E)) + ⟨y,hy⟩)) = fun s => exp (x s + y s) :=
    funext fun s => exp_eval _ s
  rw [he] at ht
  simpa only [ContinuousMap.pow_apply,ContinuousMap.mul_apply,exp_eval,
    ContinuousMap.smul_apply,ContinuousMap.coe_mk] using ht

end
end PolymerGas.Pressure
