import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Module

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R r C : ℝ}

/-- Every point is reached at parameter i on a line real on the slice.
The parameter zero stays in the same open ball. -/
def RealSlice (H : E → Prop) : Prop :=
  ∀ x : E, ∃ a b : E, ‖a‖ ≤ ‖x‖ ∧ a + Complex.I • b = x ∧
    ∀ t : ℝ, H (a + (t : ℂ) • b)

theorem slice_identity {H : E → Prop} (hs : RealSlice H) {g : E → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 R))
    (hz : ∀ x ∈ ball 0 R, H x → g x = 0) (x : E) (hx : x ∈ ball 0 R) : g x = 0 := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨a,b,ha,hab,hH⟩ := hs x
  let L : ℂ → E := fun z => a + z • b
  let D := L ⁻¹' ball 0 R
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  have ho : IsOpen D := isOpen_ball.preimage hl.continuous
  have hc : Convex ℝ D :=
    ((convex_ball (0 : E) R).translate_preimage_right a).linear_preimage
      (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight b).restrictScalars ℝ)
  have h0 : (0 : ℂ) ∈ D := by
    simpa [D,L,mem_ball] using ha.trans_lt (by simpa [mem_ball] using hx : ‖x‖ < R)
  have hi : Complex.I ∈ D := by simpa [D,L,hab] using hx
  have hg : AnalyticOnNhd ℂ (g ∘ L) D :=
    (hd.comp hl.differentiableOn (fun _ h => h)).analyticOnNhd ho
  have hcl : (0 : ℂ) ∈ closure ({z | (g ∘ L) z = 0} \ {(0 : ℂ)}) := by
    obtain ⟨δ,hδ,hd'⟩ := Metric.isOpen_iff.mp ho _ h0
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hδ hε)
    have he : dist (t : ℂ) 0 = t := by simp [abs_of_pos ht]
    refine ⟨t,⟨hz _ (hd' (mem_ball.mpr (he.trans_lt (lt_min_iff.mp ht').1))) (hH t),?_⟩,?_⟩
    · simpa using ht.ne'
    · rw [dist_comm,he]
      exact (lt_min_iff.mp ht').2
  have h := hg.eqOn_of_preconnected_of_mem_closure (g := fun _ => 0)
    analyticOnNhd_const hc.isPreconnected h0 hcl hi
  simpa [L,hab] using h

theorem realSlice_of_involution (T : E → E)
    (hadd : ∀ x y, T (x+y) = T x + T y)
    (hsmul : ∀ (c : ℂ) x, T (c • x) = starRingEnd ℂ c • T x)
    (hinv : ∀ x, T (T x) = x) (hbound : ∀ x, ‖T x‖ ≤ ‖x‖) :
    RealSlice (fun x => T x = x) := by
  intro x
  let a := (2 : ℂ)⁻¹ • (x + T x)
  let b := (-Complex.I / 2) • (x + (-1 : ℂ) • T x)
  have ha : T a = a := by
    simp only [a,hsmul,hadd,hinv,map_inv₀,map_ofNat,add_comm]
  have hb : T b = b := by
    simp only [b,hsmul,hadd,hinv,map_div₀,map_neg,Complex.conj_I,map_ofNat,map_one]
    module
  refine ⟨a,b,?_,?_,?_⟩
  · unfold a
    rw [norm_smul,norm_inv]
    norm_num
    linarith [norm_add_le x (T x),hbound x]
  · unfold a b
    rw [smul_smul,show Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ by
      rw [← mul_div_assoc,mul_neg,Complex.I_mul_I]; ring]
    module
  · intro t
    rw [hadd,ha,hsmul,hb,Complex.conj_ofReal]

end
end PolymerGas.Pressure
