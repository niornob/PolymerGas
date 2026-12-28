import PolymerGas.Thermal.UniformTail
import PolymerGas.Thermal.EventMono
import PolymerGas.Thermal.SpatialWinding
import PolymerGas.Thermal.WindingScale

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Filter Pressure Quantum

variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

def WindingUpper (c : ℝ) (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))) : Prop :=
  probability (X) (k+1) (electricWinding k) ρ ≤ Real.exp (-c*(L:ℝ)^(k+1)) ∧
  probability (X) (k+1) (magneticWinding h) ρ ≤ Real.exp (-c*(L:ℝ)^(q+1))

theorem winding_of_tail (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))) (hρ : Density ρ)
    {c : ℝ} (ht : ∀ r : ℕ, L ≤ r →
      probability (X) (k+1) (componentEvent h r) ρ ≤ Real.exp (-c*r)) :
    WindingUpper h c ρ := by
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  obtain ⟨he,hm⟩ := winding_subset (N := N) (L := L) h
  have hl (j : ℕ) : L ≤ L^(j+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _)
  constructor
  · exact (probability_mono P hρ he).trans ((ht _ (hl k)).trans_eq (by rw [Nat.cast_pow]))
  · exact (probability_mono P hρ hm).trans ((ht _ (hl q)).trans_eq (by rw [Nat.cast_pow]))

/-- Both upper exponents, uniformly over temperatures and allowed meshes.
The reverse inequalities at fixed temperature are separate statements. -/
theorem winding_upper {ε : ℝ} (hb : 0 < N * ε) (ht : N * ε ≤ threshold D) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (Jmin β s : ℝ),
      Extended N D (k+2) ε Jmin β s →
      (∀ a, Jmin ≤ (u.J a).re) → (∀ a, Jmin ≤ (u.K a).re) →
      (∀ c, ∑ j, ‖u.f c j‖ ≤ s) → (∀ c, ∑ j, ‖u.g c j‖ ≤ s) →
      let c := decayRate D (N*ε)/2
      0 < c ∧ WindingUpper h c
        (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ∧
      ∀ M : ℕ, ⌊β/duration ε Jmin⌋₊ ≤ M → WindingUpper h c
        (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) := by
  obtain ⟨hC,hc,_⟩ := long_constants N D k (by omega) hb ht
  filter_upwards [uniform_component_tail (N := N) h,absorb_polynomial (D+1) hC hc] with L hL hs
  intro _ u Jmin β s hr hJ hK hf hg
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  have hβ := (hr.duration_pos.trans_le hr.cold).le
  have hp := NeZero.pos L
  have hbound := hL u ε Jmin β s hr hJ hK hf hg
  refine ⟨half_pos hc,winding_of_tail h _ (gibbs_density P u hβ) ?_,?_⟩
  · exact fun r hrl => (hbound r (hp.trans_le hrl)).2.2.1.trans (hs r hrl)
  · intro M hM
    haveI : NeZero M := ⟨((blocks_pos hr.duration_pos hr.cold).trans_le hM).ne'⟩
    exact winding_of_tail h _ (sym_density P u hβ M)
      (fun r hrl => ((hbound r (hp.trans_le hrl)).2.2.2 M hM).trans (hs r hrl))

end
end PolymerGas.Thermal
