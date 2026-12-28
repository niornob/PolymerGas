import PolymerGas.Pressure.FixedVolume
import PolymerGas.Pressure.ExtendedBall

/-! The quantum pressure for extended defects, with balanced temporal blocks. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N m D k : ℕ} [NeZero m] [NeZero N] {ε A B β s : ℝ}

theorem eventually_extended_volumes (hs : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) (hB : A ≤ B) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (_ : ∀ a, A ≤ J a ∧ J a ≤ B) (_ : ∀ c, A ≤ K c ∧ K c ≤ B),
    VolumeBounds ((L:ℝ)^D) (pressureCost N D k m β B r) r m
      (trotterFamily (torus (ZMod N) D L) (k+1) β (fun a => J a) (fun c => K c))
      (meshes m (fun M _ hM => extendedDensity (N := N) (k := k) J K
        (TimeBlocks.balanced M m hM) β)) := by
  obtain ⟨r,hr,h⟩ := extended_room hs
  obtain ⟨R,hR,ha⟩ := eventually_extended_analytic h hm hB
  refine ⟨r,hr,?_⟩
  filter_upwards [ha,extended_pressure h hm hB] with L hd hp
  intro _ J K hj hk
  refine volume_bounds _ _ _ _ _ h.source hR _ (fun M _ hM => (hd M J K hM hj hk).1) ?_ ?_
  · intro M _ hM
    have hz := source_origin (N := N) (I := (torus (ZMod N) D L).cell ((k:ℤ)+1+1))
    rw [extendedDensity,hz.1,hz.2]
    exact (hp M J K 0 0 hM hj hk (by simp) (by simp)
      (by simpa using fun _ : (torus (ZMod N) D L).cell ((k:ℤ)+1+1) => h.source)).1
  · intro M _ hM t ht
    have hc := hp M J K _ _ hM hj hk (read_zero Sum.inr t) (read_zero Sum.inl t) ht
    exact ⟨hc.2.1,hc.2.2.1⟩

theorem eventually_extended_limit (hs : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) (hB : A ≤ B) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (_ : ∀ a, A ≤ J a ∧ J a ≤ B) (_ : ∀ c, A ≤ K c ∧ K c ≤ B),
    QuantumPressure ((L:ℝ)^D) (pressureCost N D k m β B r) r
      (quantumFamily (torus (ZMod N) D L) (k+1) β (fun a => J a) (fun c => K c))
      (meshes m (fun M _ hM => extendedDensity (N := N) (k := k) J K
        (TimeBlocks.balanced M m hM) β)) := by
  obtain ⟨r,hr,hv⟩ := eventually_extended_volumes hs hm hB
  refine ⟨r,hr,?_⟩
  filter_upwards [hv] with L hl
  intro _ J K hj hk
  exact VolumeBounds.quantum _ _ _ _ _ (hs.source.trans hr.le) (hl J K hj hk)

end
end PolymerGas.Pressure
