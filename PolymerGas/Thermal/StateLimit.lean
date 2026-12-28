import PolymerGas.Thermal.Symmetric

namespace PolymerGas.Thermal
open Matrix NormedSpace Quantum Pressure Filter Topology
open scoped Classical Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)

def normalize {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) := A.trace⁻¹ • A

theorem trace_normalize {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : A.trace ≠ 0) :
    trace (normalize A) = 1 := by rw [normalize,trace_smul,smul_eq_mul,inv_mul_cancel₀ h]

def symPower (β : ℝ) (M : ℕ) := symStep X p J K g f (↑(β/M : ℝ)) ^ M

def gibbsWeight (β : ℝ) := exp ((-(β:ℂ)) • (Hz X p K f + Hx X p J g))

def symState (β : ℝ) (M : ℕ) := normalize (symPower X p J K g f β M)

def gibbsState (β : ℝ) := normalize (gibbsWeight X p J K g f β)

theorem sym_limit (β : ℝ) :
    Tendsto (symPower X p J K g f β) atTop (𝓝 (gibbsWeight X p J K g f β)) := by
  have ht : Tendsto (fun n : ℕ => (↑(β/n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun n : ℕ => β/(n:ℝ)) atTop (𝓝 0))
  have hc : Continuous (halfZ X p K f) := by unfold halfZ; fun_prop
  have h₁ := (hc.tendsto 0).comp ht
  have h₂ := (hc.tendsto (-0)).comp ht.neg
  have hz : halfZ X p K f 0 = 1 := by simp [halfZ]
  simp only [neg_zero,hz,Function.comp_def] at h₁ h₂
  unfold symPower
  simp_rw [sym_power]
  simpa only [one_mul,mul_one,gibbsWeight] using
    (h₂.mul (transfer_limit X p β J K g f)).mul h₁

theorem normalized_limit (β : ℝ) (h : quantumTrace X p β J K g f ≠ 0) :
    Tendsto (symState X p J K g f β) atTop (𝓝 (gibbsState X p J K g f β)) := by
  have ht := quantum_trace_limit X p β J K g f
  simp_rw [← sym_trace] at ht
  exact (ht.inv₀ h).smul (sym_limit X p J K g f β)

end
end PolymerGas.Thermal
