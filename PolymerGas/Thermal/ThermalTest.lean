import PolymerGas.Thermal.UniformTail
import PolymerGas.Thermal.GoodEvent
import PolymerGas.Thermal.LogCut
import PolymerGas.Thermal.LogTail

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Quantum Filter
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

theorem good_mass {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    {ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))} (hρ : Density ρ)
    (ht : ∀ r : ℕ, 0 < r → probability (X) (k+1) (componentEvent h r) ρ ≤
      K * (L:ℝ)^(D+1) * Real.exp (-c*r)) :
    1 - K/L ≤ probability (X) (k+1) (goodEvent h (logCut D c L)) ρ ∧
      probability (X) (k+1) (goodEvent h (logCut D c L)) ρ ≤ 1 := by
  refine ⟨?_,(probability_bounds (Point.gridPair N D L (k+1) (q+1) (by omega)) _ hρ).2⟩
  rw [good_probability h _ hρ]
  apply sub_le_sub_left
  refine (ht _ (Nat.succ_pos _)).trans ?_
  rw [Nat.cast_succ,mul_assoc]
  simpa only [mul_one_div] using
    (mul_le_mul_of_nonneg_left (log_test_bound hc (logCut_spec D L hc)) hK.le)

/-- One logarithmic cutoff and one error bound for both thermal states.
The mesh, temperature, couplings and sources can all vary with the volume. -/
theorem uniform_good_test {ε : ℝ} (he : 0 < N * ε) (ht : N * ε ≤ threshold D) :
    let K := 2 * degeneracy N D k * decayFactor D (N*ε)
    let c := decayRate D (N*ε)
    ∀ᶠ L : ℕ in atTop, 2 * logCut D c L + 2 < L ∧
      ∀ [NeZero L] (u : HermitianData (torus (ZMod N) D L) (k+1)) (J β s : ℝ),
      Extended N D (k+2) ε J β s →
      (∀ a, J ≤ (u.J a).re) → (∀ a, J ≤ (u.K a).re) →
      (∀ b, ∑ j, ‖u.f b j‖ ≤ s) → (∀ b, ∑ j, ‖u.g b j‖ ≤ s) →
      let test := probability (torus (ZMod N) D L) (k+1) (goodEvent h (logCut D c L))
      1 - K/L ≤ test (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ∧
      ∀ M : ℕ, ⌊β/duration ε J⌋₊ ≤ M →
        1 - K/L ≤ test (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) := by
  obtain ⟨hK,hc,_⟩ := long_constants N D k (by omega) he ht
  dsimp only
  filter_upwards [uniform_component_tail (N := N) h,logCut_fits D hc] with L hl hfit
  refine ⟨hfit,?_⟩
  intro _ u J β s hr hj hk hf hg
  have hb := (hr.duration_pos.trans_le hr.cold).le
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  have hh := hl u ε J β s hr hj hk hf hg
  refine ⟨(good_mass h hK hc (gibbs_density P u hb) (fun r hr' => (hh r hr').2.2.1)).1,?_⟩
  intro M hm
  haveI : NeZero M := ⟨((blocks_pos hr.duration_pos hr.cold).trans_le hm).ne'⟩
  exact (good_mass h hK hc (sym_density P u hb M) (fun r hr' => (hh r hr').2.2.2 M hm)).1

end
end PolymerGas.Thermal
