import PolymerGas.Pressure.ExtendedHolomorphic
import PolymerGas.Pressure.ExtendedRoom

/-! The holomorphic pressure bound for extended defects is uniform in the allowed mesh sizes. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N m D k : ℕ} [NeZero m] [NeZero N] {ε A B β s : ℝ}

def extendedDensity {M L : ℕ} [NeZero L] [NeZero M]
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (T : TimeBlocks M m) (β : ℝ) (t : Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1))) :=
  finitePressure J K (clockSource t) (shiftSource t) T β

theorem eventually_extended_analytic (hs : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) (hB : A ≤ B) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (hM : m ≤ M) (_ : ∀ a, A ≤ J a ∧ J a ≤ B) (_ : ∀ c, A ≤ K c ∧ K c ≤ B),
    let V := Metric.ball (0 : Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1))) r
    let P := extendedDensity (N := N) (k := k) J K (TimeBlocks.balanced M m hM) β
    DifferentiableOn ℂ P V ∧ ∀ t ∈ V, ‖P t‖ ≤ pressureCost N D k m β B r := by
  obtain ⟨r,hr,h⟩ := extended_room hs
  refine ⟨r,hr,?_⟩
  filter_upwards [extended_pressure h hm hB,eventually_small D m] with L hp hl
  intro _ M _ J K hM hj hk
  have hd : (k : ℤ)+1+1+(((D:ℤ)-k-4)+1)+1 = D := by omega
  refine ⟨extended_holomorphic hd J K h hm hM (fun a => (hj a).1) (fun c => (hk c).1) hl.le,?_⟩
  intro t ht
  have hv := (norm_le_iff t h.source).mp (le_of_lt (by simpa using ht : ‖t‖ < r))
  exact (hp M J K _ _ hM hj hk (read_zero Sum.inr t) (read_zero Sum.inl t) hv).2.2.1

end
end PolymerGas.Pressure
