import PolymerGas.Thermal.FullTail
import PolymerGas.Thermal.ComponentProbability

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure

variable {N D L k q m : ℕ} [NeZero N] [NeZero L] [NeZero m]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ) (n : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L
open Filter Topology

variable {ε Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ (u.J a).re) (hK : ∀ a, Jmin ≤ (u.K a).re)
    (hf : ∀ c, ∑ j, ‖u.f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖u.g c j‖ ≤ s)
    (hm : m = ⌊β/duration ε Jmin⌋₊)
    (r j : ℕ) (he : 2 * (k+2) * j < r) (hv : 2 * (q+2) * j < r)
    (hl : 2 * largeCost D m L ≤ Real.log (3/2))

include hr hJ hK hf hg hm he hv hl

theorem finite_tail (hn : m ≤ n+1) :
    let T := TimeBlocks.balanced (n+2) m (by omega)
    (componentRatio h u β n T r).re ≤ 18 * volume D L m * ratio D (N*ε) ^ j := by
  intro T
  obtain ⟨hc,hc'⟩ := refined_control h u β n hr hJ hK hf hg hm hn
  obtain ⟨ha,ha'⟩ := refined_layers h u β n hr hJ hK hf hg hm hn
  have hp := (component_probability h u β n T r (hr.duration_pos.trans_le hr.cold).le).2.2.2
  exact full_tail h T r _ _ hr.small.1 hr.small.2 hc hc' ha ha' (by omega) (by omega)
    j (by simpa using he) (by simpa using hv) hl hp

theorem gibbs_tail :
    probability (X) (k+1) (componentEvent h r) (gibbsState (X) (k+1) u.J u.K u.g u.f β) ≤
      18 * volume D L m * ratio D (N*ε) ^ j := by
  have hb := (hr.duration_pos.trans_le hr.cold).le
  have hlim := ratio_limit (Point.gridPair N D L (k+1) (q+1) (by omega))
    u hb (componentEvent h r)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop m] with i hi
  have hi' := finite_tail h u β i hr hJ hK hf hg hm r j he hv hl (by omega)
  exact (congrArg Complex.re (component_ratio_eq h u β i
    (TimeBlocks.balanced (i+2) m (by omega)) r)).symm.le.trans hi'

end
end PolymerGas.Thermal
