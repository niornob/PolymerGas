import PolymerGas.Thermal.ThermalBounds
import PolymerGas.Thermal.WindingRate

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Quantum Filter
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

def DefectBounds (K c b : ℝ) (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))) :
    Prop :=
  (∀ r : ℕ, 0 < r →
    probability (X) (k+1) (componentEvent h r) ρ ≤
      K * (L:ℝ)^(D+1) * Real.exp (-c*r)) ∧
  WindingRate h (c/2) b ρ

/-- The manuscript sources are indexed by nonzero modes. Extending them
by zero gives exactly the full mode sum in thermal_defects. -/
theorem source_zero_extension (g f : ZMod N → ℂ) (hg : g 0 = 0) (hf : f 0 = 0) :
    (∑ j, (‖g j‖ + ‖f j‖)) = ∑ j ∈ Finset.univ.erase 0, (‖g j‖ + ‖f j‖) := by
  rw [← Finset.sum_erase_add _ (fun j => ‖g j‖ + ‖f j‖) (Finset.mem_univ (0 : ZMod N))]
  simp [hg,hf]

/-- Theorem 4.4(i). The cutoff is uniform in the temperature, mesh, data
and source strength. Only the upper bound on the negative log depends
on the fixed inverse temperature. The physical degree is k+2. -/
theorem thermal_defects (hN : 2 ≤ N) {ε : ℝ} (he : 0 < N * ε) (ht : N * ε ≤ threshold D) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (J C β s : ℝ),
      Extended N D (k+2) ε J β s → J ≤ C →
      (∀ a, J ≤ (u.J a).re ∧ (u.J a).re ≤ C) →
      (∀ c, J ≤ (u.K c).re ∧ (u.K c).re ≤ C) →
      (∀ b, ∑ j, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) →
      let K := 2 * degeneracy N D k * decayFactor D (N*ε)
      let c := decayRate D (N*ε)
      let b := sheetRate N D k q β C (2 * duration ε J)⁻¹
      0 < K ∧ 0 < c ∧ 0 < b ∧
      DefectBounds h K c b
        (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ∧
      ∀ M : ℕ, ⌊β/duration ε J⌋₊ ≤ M →
        DefectBounds h K c b (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) := by
  letI := coefficient_nontrivial hN
  filter_upwards [uniform_component_tail (N := N) h,winding_upper h he ht,
    eventually_ge_atTop 7] with L htail hup hl
  intro _ u J C β s hr hJC hJ hK hsrc
  have hf := fun b => (source_components (hsrc b)).1
  have hg := fun b => (source_components (hsrc b)).2.1
  have hsource := fun b => (source_components (hsrc b)).2.2.trans (thermal_source_cap hr)
  have hJ' := fun a => real_coupling_bound (u.realJ a) hr.coupling.le (hJ a).1 (hJ a).2
  have hK' := fun a => real_coupling_bound (u.realK a) hr.coupling.le (hK a).1 (hK a).2
  have hb := (hr.duration_pos.trans_le hr.cold).le
  have hC := hr.coupling.le.trans hJC
  have hs := hr.source.trans (thermal_source_cap hr)
  have hT := htail u ε J β s hr (fun a => (hJ a).1) (fun c => (hK c).1) hf hg
  obtain ⟨_,hG,hM⟩ := hup u J β s hr (fun a => (hJ a).1) (fun c => (hK c).1) hf hg
  have h1 := hT 1 Nat.one_pos
  refine ⟨h1.1,h1.2.1,sheetRate_pos,⟨fun r hr' => (hT r hr').2.2.1,?_⟩,?_⟩
  · exact winding_rate h hG (winding_lower h u hb hC hs hJ' hK' hsource hl)
  · intro M hm
    haveI : NeZero M := ⟨((blocks_pos hr.duration_pos hr.cold).trans_le hm).ne'⟩
    exact ⟨fun r hr' => (hT r hr').2.2.2 M hm,winding_rate h (hM M hm)
      (winding_lower_mesh h u hb hC hs hJ' hK' hsource hl M)⟩

end
end PolymerGas.Thermal
