import PolymerGas.Pressure.Stability
import PolymerGas.Pressure.UniformLog
import PolymerGas.Pressure.RepeatPressure

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Cubical Quantum
open scoped Classical
noncomputable section

variable {N D p m : ℕ} [NeZero N] [NeZero m]

/-- Fixed couplings may vary with volume. Only the last clause of part (i)
uses data repeated from a single oriented cell. -/
structure PressureFamily (N D p m : ℕ) [NeZero N] [NeZero m] where
  allowed : ∀ L : ℕ, [NeZero L] → (Cell D L p → ℝ) → (Cell D L ((p:ℤ)+1+1) → ℝ) → Prop
  repeats : ∀ (q L : ℕ) [NeZero q] [NeZero L] J K, allowed q J K →
    allowed L (fun a => J (periodCell q a)) (fun c => K (periodCell q c))
  density : ∀ L : ℕ, [NeZero L] → (Cell D L p → ℝ) → (Cell D L ((p:ℤ)+1+1) → ℝ) →
    ∀ M : ℕ, [NeZero M] → m ≤ M → CellSources N D p L → ℂ
  series : ∀ L : ℕ, [NeZero L] → (Cell D L p → ℝ) → (Cell D L ((p:ℤ)+1+1) → ℝ) →
    ∀ M : ℕ, [NeZero M] → m ≤ M → LogSeries (CellSources N D p L)

variable (H : PressureFamily N D p m)

def PressureFamily.finite (L : ℕ) [NeZero L] (J : Cell D L p → ℝ)
    (K : Cell D L ((p:ℤ)+1+1) → ℝ) := meshes m (H.density L J K)

def StableVolumes (β C R δ B : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] J K, H.allowed L J K →
    Stability ((L:ℝ)^D) C R m
      (trotterFamily (torus (ZMod N) D L) p β (fun a => J a) (fun c => K c))
      (quantumFamily (torus (ZMod N) D L) p β (fun a => J a) (fun c => K c))
      (H.finite L J K) ∧
    ∀ (M : ℕ) [NeZero M] (hM : m ≤ M),
      AbsoluteLog (H.series L J K M hM) (closedBall 0 R) ((L:ℂ)^D) (H.finite L J K M) δ (B * (L:ℝ)^D)

def PeriodicLimit (R : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] J K, H.allowed q J K →
    PeriodicConvergence (N := N) (d := D) (p := p) q m R
      (fun L _ => H.finite L (fun a => J (periodCell q a)) (fun c => K (periodCell q c)))

/-- Theorem 4.3(i). The radius and the cost precede all choices of volume,
mesh, admissible coupling arrays and source coefficients. -/
def Thermodynamic (β s : ℝ) : Prop :=
  ∃ R C δ B : ℝ, s < R ∧ 0 < δ ∧ StableVolumes H β C R δ B ∧ PeriodicLimit H R

theorem StableVolumes.periodic {r : ℕ} {β C R δ B : ℝ} (hd : p+1+(r+1) = D)
    (hb : 0 ≤ β) (hr : 0 ≤ R) (h : StableVolumes H β C R δ B) : PeriodicLimit H R := by
  intro q _ J K ha
  apply periodic_of_volumes J K hd hb hr (C := C)
  filter_upwards [h] with L hl
  intro _ M hm
  exact ((hl _ _ (H.repeats q L J K ha)).1.finite M hm).branch

theorem assemble_pressure {r : ℕ} {β C R s δ B : ℝ} (hd : p+1+(r+1) = D)
    (hb : 0 ≤ β) (hs : 0 ≤ s) (hr : s < R)
    (hd' : 0 < δ) (h : StableVolumes H β C R δ B) : Thermodynamic H β s :=
  ⟨R,C,δ,B,hr,hd',h,StableVolumes.periodic H hd hb (hs.trans hr.le) h⟩

end
end PolymerGas.Pressure
