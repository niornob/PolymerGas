import PolymerGas.Thermal.StateLimit
import PolymerGas.Thermal.TraceNorm
import PolymerGas.Pressure.BoxLimit
import PolymerGas.Pressure.Deletion

namespace PolymerGas.Thermal
open Matrix NormedSpace Quantum Duality Pressure Filter Topology
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (u : HermitianData X p) {β : ℝ} (hb : 0 ≤ β)

def Density {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.PosSemidef ∧ A.trace = 1

theorem normalize_density {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (ht : 0 < A.trace.re) : Density (normalize A) := by
  have hn : A.trace ≠ 0 := fun h => ht.ne' (by rw [h]; rfl)
  exact ⟨ha.smul (inv_nonneg.mpr ha.trace_nonneg),trace_normalize hn⟩

include P in
theorem sym_psd (β : ℝ) (M : ℕ) :
    (symPower X p u.J u.K u.g u.f β M).PosSemidef := by
  let a := -(β / M / 2)
  let b := -(β / M)
  have hz := (show IsSelfAdjoint a by simp [IsSelfAdjoint]).smul (self_z u)
  have hx := (show IsSelfAdjoint b by simp [IsSelfAdjoint]).smul (self_x u P)
  have h := (hx.exp_nonneg.posSemidef.mul_mul_conjTranspose_same
    (exp (a • Hz X p u.K u.f))).pow M
  rw [show (exp (a • Hz X p u.K u.f))ᴴ = exp (a • Hz X p u.K u.f) from hz.exp] at h
  unfold symPower symStep halfZ fullX
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_div,← Complex.ofReal_neg,
    ← Complex.ofReal_neg, Complex.coe_smul,Complex.coe_smul]
  exact h

include hb P

theorem sym_density (M : ℕ) [NeZero M] : Density (symState X p u.J u.K u.g u.f β M) := by
  apply normalize_density (sym_psd P u β M)
  rw [symPower,sym_trace]
  exact (positive_transfer u P hb M).1

theorem gibbs_density : Density (gibbsState X p u.J u.K u.g u.f β) := by
  apply normalize_density
  · rw [gibbsWeight,← Complex.ofReal_neg,Complex.coe_smul]
    exact ((show IsSelfAdjoint (-β) by simp [IsSelfAdjoint]).smul
      ((self_z u).add (self_x u P))).exp_nonneg.posSemidef
  · rw [gibbsWeight,← Complex.ofReal_neg,Complex.coe_smul]
    exact (box_pos hb (self_z u) (self_x u P)).1

theorem state_limit :
    Tendsto (symState X p u.J u.K u.g u.f β) atTop (𝓝 (gibbsState X p u.J u.K u.g u.f β)) := by
  apply normalized_limit
  rw [quantumTrace,← Complex.ofReal_neg,Complex.coe_smul]
  intro hz
  have h := (box_pos hb (self_z u) (self_x u P)).1
  rw [boxTrace,hz] at h
  exact lt_irrefl _ h

theorem trace_norm_limit :
    Tendsto (fun M => traceNorm (symState X p u.J u.K u.g u.f β M -
      gibbsState X p u.J u.K u.g u.f β)) atTop (𝓝 0) := by
  simpa only [sub_self,traceNorm_zero,Function.comp_def] using
    (continuous_traceNorm.tendsto _).comp ((state_limit P u hb).sub_const
      (gibbsState X p u.J u.K u.g u.f β))

end
end PolymerGas.Thermal
