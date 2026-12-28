import PolymerGas.Pressure.Family
import PolymerGas.Pressure.ExtendedSeries
import PolymerGas.Pressure.BlockFloor

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Cubical Activity Gas Quantum
open scoped Classical
noncomputable section

variable {N D k m : ℕ} [NeZero N] [NeZero m] {ε A B β s : ℝ}

def extendedFamily (β A B : ℝ) : PressureFamily N D (k+1) m where
  allowed _ _ J K := (∀ a, A ≤ J a ∧ J a ≤ B) ∧ (∀ c, A ≤ K c ∧ K c ≤ B)
  repeats _ _ _ _ _ _ h := ⟨fun _ => h.1 _,fun _ => h.2 _⟩
  density _ _ J K M _ hm := extendedDensity (k := k) J K (TimeBlocks.balanced M m hm) β
  series _ _ J K M _ hm := extendedSeries (k := k) (q := (D:ℤ)-k-4) (by omega)
    J K (TimeBlocks.balanced M m hm) β

theorem extended_stability (hs : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) (hB : A ≤ B) :
    Thermodynamic (extendedFamily (N := N) (D := D) (k := k) (m := m) β A B) β s := by
  obtain ⟨r,hr,h⟩ := extended_room hs
  obtain ⟨R,hR,hv⟩ := eventually_extended_volumes h hm hB
  refine assemble_pressure _ (B := 2^(D+1)*(m:ℝ))
    (C := pressureCost N D k m β B R)
    (r := D-(k+1)-2) (by have := hs.range; omega) (floor_ready hs).2.1.le hs.source hr zero_lt_one ?_
  filter_upwards [hv,eventually_small D m] with L hl he
  intro _ J K hJK
  obtain ⟨hj,hk⟩ := hJK
  refine ⟨volume_stability _ _ _ _ _ h.source ((hl J K hj hk).shrink hR.le),?_⟩
  intro M _ hM
  rw [PressureFamily.finite,meshes_apply _ hM]
  exact extended_series (q := (D:ℤ)-k-4) (by omega) J K h hm hM
    (fun a => (hj a).1) (fun c => (hk c).1) he.le

/-- Part (ii) holds at every positive side, without a periodic extension. -/
def Suppression (N D k m : ℕ) [NeZero N] [NeZero m] (β A s : ℝ) : Prop :=
  ∀ (L M : ℕ) [NeZero L] [NeZero M] (hM : m ≤ M)
    (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ)
    (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
    (_ : ∀ a, A ≤ J a) (_ : ∀ c, A ≤ K c)
    (x : CellSources N D (k+1) L), ‖x‖ ≤ s →
    let h : (k : ℤ)+1+1+(((D:ℤ)-k-4)+1)+1 = D := by omega
    Bounds (pairKernel h (by omega) (TimeBlocks.balanced M m hM) N L)
      (Sum.elim (traceE (β/M) J (clockSource x)) (traceM h (β/M) K (shiftSource x)))
      (Sum.elim siteSize siteSize) D L m

theorem extended_suppression (hs : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) : Suppression N D k m β A s := by
  intro L M _ _ hM J K hj hk x hx
  exact cluster_bounds (q := (D:ℤ)-k-4) (by omega) J K _ _ hs hm hM hj hk
    (read_zero Sum.inr x) (read_zero Sum.inl x) ((norm_le_iff x hs.source).mp hx)

end
end PolymerGas.Pressure
