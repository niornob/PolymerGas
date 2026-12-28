import PolymerGas.Pressure.CutCost
import PolymerGas.Point.GridPair
import PolymerGas.Pressure.BoxLimit

/-! The Hermitian pressure per unit volume changes little when the torus is cut. -/

namespace PolymerGas.Pressure
open Cubical Quantum
open scoped Classical
noncomputable section

variable {N d L l p : ℕ} [NeZero N] [NeZero L]
variable (u : HermitianData (torus (ZMod N) d L) p)
open Filter Topology

def realDensity (β : ℝ) (M : ℕ) :=
  Real.log (perturbedTrace u β M).re / (L:ℝ)^d

def realQuantumDensity (β : ℝ) :=
  Real.log (boxTrace (Hz (torus (ZMod N) d L) p u.K u.f) (Hx (torus (ZMod N) d L) p u.J u.g) β).re / (L:ℝ)^d

theorem real_mesh_limit {s : ℕ} (hd : p+1+(s+1) = d) {β : ℝ} (hb : 0 ≤ β) :
    Tendsto (realDensity u β) atTop (𝓝 (realQuantumDensity u β)) := by
  have hh := box_log_limit hb (self_z u) (self_x u (Point.gridPair N d L p s hd))
  unfold realDensity realQuantumDensity perturbedTrace
  simp_rw [transfer_layers]
  exact hh.div_const _

theorem cut_pressure {r : ℕ} (hd : p+1+(r+1) = d) (hl : 2 ≤ l)
    {β C s : ℝ} (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hj : ∀ a, ‖u.J a‖ ≤ C) (hk : ∀ c, ‖u.K c‖ ≤ C)
    (hu : ∀ b, ∑ j, (‖u.g b j‖ + ‖u.f b j‖) ≤ s)
    (M : ℕ) [NeZero M] :
    dist (realDensity u β M) (realDensity (cutData u l) β M) ≤
      β * siteCost d p C s * boundaryRate d L l := by
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have he := cut_cost u hl hC hs hj hk hu
  have hx := compare_transfer_logs u (cutData u l) (Point.gridPair N d L p r hd) hb M he
  rw [Real.dist_eq,realDensity,realDensity,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (L:ℝ)^d),
    div_le_iff₀ (by positivity)]
  exact hx.trans (le_of_eq (by ring))

end
end PolymerGas.Pressure
