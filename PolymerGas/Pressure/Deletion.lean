import PolymerGas.Pressure.PhysicalLayers
import PolymerGas.Pressure.ChangeCost

/-! The Hermitian source condition, the transfer trace and a bound by coefficient changes. -/

namespace PolymerGas.Pressure
open Matrix Quantum Duality
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

structure HermitianData (X : Cellular (ZMod N)) (p : ℕ) where
  J : X.cell p → ℂ
  K : X.cell (p+1+1) → ℂ
  g : X.cell (p+1) → ZMod N → ℂ
  f : X.cell (p+1) → ZMod N → ℂ
  realJ : ∀ a, starRingEnd ℂ (J a) = J a
  realK : ∀ c, starRingEnd ℂ (K c) = K c
  shift : ∀ b j, starRingEnd ℂ (g b j) = g b (-j)
  clock : ∀ b j, starRingEnd ℂ (f b j) = f b (-j)

variable (u w : HermitianData X p)

def perturbedTrace (β : ℝ) (M : ℕ) :=
  trace ((transfer X p (↑(β/M : ℝ)) u.J u.K u.g u.f)^M)

def editCost := changeCost u.K w.K u.f w.f + changeCost u.J w.J u.g w.g

theorem deletion_bound :
    ‖Hz X p u.K u.f - Hz X p w.K w.f‖ + ‖Hx X p u.J u.g - Hx X p w.J w.g‖ ≤ editCost u w := by
  refine add_le_add (hamiltonian_change _ _ ?_ ?_ _ _ _ _) (hamiltonian_change _ _ ?_ ?_ _ _ _ _)
  · exact fun _ => (clock_norm _).le
  · exact fun _ => (clock_norm _).le
  · exact fun _ => (shift_norm _).le
  · exact fun _ => (shift_norm _).le

theorem self_z : IsSelfAdjoint (Hz X p u.K u.f) :=
  Hz_hermitian _ _ u.realK u.clock

theorem self_x (P : SpatialPair X Y p s) : IsSelfAdjoint (Hx X p u.J u.g) :=
  P.Hx_hermitian _ _ u.realJ u.shift

variable (P : SpatialPair X Y p s) {β E : ℝ} (hβ : 0 ≤ β) (M : ℕ) [NeZero M]
include P hβ

theorem positive_transfer :
    0 < (perturbedTrace u β M).re ∧ (perturbedTrace u β M).im = 0 := by
  rw [perturbedTrace,transfer_layers]
  exact ⟨layer_pos hβ M (self_z u) (self_x u P),
    (Complex.nonneg_iff.mp (layer_nonneg (self_z u) (self_x u P) β M)).2.symm⟩

theorem compare_transfer (he : editCost u w ≤ E) :
    Real.exp (-(β*E)) * (perturbedTrace w β M).re ≤ (perturbedTrace u β M).re ∧
    (perturbedTrace u β M).re ≤ Real.exp (β*E) * (perturbedTrace w β M).re := by
  unfold perturbedTrace
  rw [transfer_layers,transfer_layers]
  exact trace_comparison hβ M (self_z u) (self_x u P) (self_z w) (self_x w P)
    (clocks_commute _ _ _ _) (shifts_commute P _ _ _ _) ((deletion_bound u w).trans he)

theorem compare_transfer_logs (he : editCost u w ≤ E) :
    |Real.log (perturbedTrace u β M).re - Real.log (perturbedTrace w β M).re| ≤ β*E := by
  unfold perturbedTrace
  rw [transfer_layers,transfer_layers]
  exact log_comparison hβ M (self_z u) (self_x u P) (self_z w) (self_x w P)
    (clocks_commute _ _ _ _) (shifts_commute P _ _ _ _) ((deletion_bound u w).trans he)

end
end PolymerGas.Pressure
