import PolymerGas.Pressure.MeshGap
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The limiting logarithm has the same exponential, bound and real normalization. -/

namespace PolymerGas.Pressure
open Filter Topology
open scoped Classical
noncomputable section

variable {E : Type} [TopologicalSpace E] {U : Set E} {o : E} {v C : ℝ}

theorem mesh_bound_limit {F P : ℕ → E → ℂ} {Z Q : E → ℂ}
    (ho : o ∈ U) (hp : ∀ᶠ n in atTop, MeshBound U o v C (F n) (P n))
    (hf : TendstoUniformlyOn F Z atTop U) (hq : TendstoUniformlyOn P Q atTop U) :
    MeshBound U o v C Z Q := by
  refine ⟨hq.continuousOn (hp.mono fun _ h => h.1).frequently,?_,fun s hs => ⟨?_,?_⟩⟩
  · have hi := Complex.continuous_im.continuousAt.tendsto.comp (hq.tendsto_at ho)
    exact tendsto_nhds_unique hi
      (tendsto_const_nhds.congr' (hp.mono fun _ h => h.2.1.symm))
  · have he := (tendsto_const_nhds (x := (v:ℂ))).mul (hq.tendsto_at hs)
    exact tendsto_nhds_unique (Complex.continuous_exp.continuousAt.tendsto.comp he)
      ((hf.tendsto_at hs).congr' (hp.mono fun _ h => (h.2.2 s hs).1.symm))
  · exact le_of_tendsto (hq.tendsto_at hs).norm (hp.mono fun _ h => (h.2.2 s hs).2)

theorem MeshBound.unique {F P Q : E → ℂ}
    (hu : IsPreconnected U) (ho : o ∈ U) (hv : 1 ≤ v)
    (hp : MeshBound U o v C F P) (hq : MeshBound U o v C F Q) :
    U.EqOn P Q := by
  have he := mesh_gap hu ho hv hp hq (fun s _ => by rw [dist_self]; positivity)
  intro s hs
  simpa using he s hs

end
end PolymerGas.Pressure
