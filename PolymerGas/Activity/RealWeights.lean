import PolymerGas.Activity.TraceWeights
import PolymerGas.Activity.ZeroFactors

/-! At zero source both normalized horizontal weights force their label to vanish. -/

namespace PolymerGas.Activity
open Quantum ComplexConjugate
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (τ : ℝ) (J : X.cell p → ℝ) (K : X.cell (p+1+1) → ℝ)

theorem static_electric (τ : ℂ) (x : ZMod N) :
    Gas.electric (Vpar τ 0) x = delta x := by
  have he : Vpar τ (0 : ZMod N → ℂ) = fun _ => 1 := by funext i; simp [Vpar,modes]
  rw [← coeff_ratio,he,coeff_one,coeff_one]
  simp [delta]

theorem static_perp (p : ℕ) (τ : ℂ) (x : ZMod N) :
    Wperp p τ 0 x = delta x := by
  have he : Vpar τ (0 : ZMod N → ℂ) = fun _ => 1 := by funext i; simp [Vpar,modes]
  rw [Wperp_coeff,he,coeff_one]
  have hi : (-1 : ZMod N)^(p+1) * x = 0 ↔ x = 0 := by
    refine ⟨fun h => ?_,fun h => by rw [h,mul_zero]⟩
    have hh := congrArg (fun y => (-1 : ZMod N)^(p+1) * y) h
    simpa only [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_zero] using hh
  simp only [delta,hi]

theorem static_magnetic (p : ℕ) (τ : ℂ) (x : ZMod N) :
    Gas.magnetic (Wperp p τ 0) x = delta x := by
  simp [Gas.magnetic,static_perp,delta]

omit [NeZero N] in
theorem delta_conj (x : ZMod N) : conj (delta x) = delta x := by
  simp [delta]

omit [NeZero N] in
theorem par_conj (τ J : ℝ) (x : ZMod N) :
    conj (Wpar τ J x) = Wpar τ J x := by
  simp [Wpar, ← Complex.exp_conj,delta_conj]

theorem static_V (i : Spacetime.Cell X p M) (x : ZMod N) :
    conj (Trace.V X p M τ (fun a => J a) 0 i x) = Trace.V X p M τ (fun a => J a) 0 i x := by
  rcases i with ⟨i,b⟩|⟨i,a⟩
  · simp [Trace.V,Vpar,modes]
  · simp [Trace.V,Vperp,delta_conj,← Complex.exp_conj]

theorem static_W (i : Spacetime.Cell X (p+1) M) (x : ZMod N) :
    conj (Trace.W X p M τ (fun a => K a) 0 i x) = Trace.W X p M τ (fun a => K a) 0 i x := by
  rcases i with ⟨i,c⟩|⟨i,b⟩
  · exact par_conj τ (K c) x
  · simp [Trace.W,static_perp,delta_conj]

theorem electric_conj (i : Spacetime.Cell X p M) (x : ZMod N) :
    conj (Gas.electric (Trace.V X p M τ (fun a => J a) 0 i) x) =
      Gas.electric (Trace.V X p M τ (fun a => J a) 0 i) x := by
  rcases i with ⟨i,b⟩|⟨i,a⟩
  · simp [Trace.V,static_electric,delta_conj]
  · simp only [Trace.V,Sum.elim_inr,vertical_eq,Gas.magnetic,map_div₀,par_conj]

end
end PolymerGas.Activity
