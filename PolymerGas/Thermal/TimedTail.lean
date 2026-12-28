import PolymerGas.Thermal.ShortTail

/-! The finite estimate only needs admissible block durations. This lets
the measurement use the same blocks as the comparison with the double cover. -/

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

    (r j : ℕ) (he : 2 * (k+2) * j < r) (hv : 2 * (q+2) * j < r)
    (hl : 2 * largeCost D m L ≤ Real.log (3/2))


include hr hJ hK hf hg he hv hl in
theorem timed_tail
    (ht : Durations m (zTime (β/((n+1:ℕ):ℝ)) n) β (duration ε Jmin))
    (hu : Durations m (xTime (β/((n+1:ℕ):ℝ)) n) β (duration ε Jmin)) :
    probability (X) (k+1) (componentEvent h r) (symState (X) (k+1) u.J u.K u.g u.f β (n+1)) ≤
      18 * volume D L m * ratio D (N*ε) ^ j := by
  let T := TimeBlocks.balanced (n+2) m ht.blocks
  obtain ⟨hc,hc'⟩ := extended_control h _ _ (fun a => (u.J a).re) (fun a => (u.K a).re)
    u.f u.g (by omega) hr hJ hK hf hg ht hu
  obtain ⟨ha,ha'⟩ := extended_layers h _ _ (fun a => (u.J a).re) (fun a => (u.K a).re)
    u.f u.g (by omega) hr hJ hK hf hg ht hu
  obtain ⟨_,htest,_,hp⟩ := component_probability h u β n T r (hr.duration_pos.trans_le hr.cold).le
  rw [probability,htest]
  exact full_tail h T r (refinedE u β n) (refinedM h u β n) hr.small.1 hr.small.2
    hc hc' ha ha' (by omega) (by omega) j (by simpa using he) (by simpa using hv) hl hp

end
end PolymerGas.Thermal
