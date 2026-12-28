import PolymerGas.Quantum.Weights

/-! Sum all star histories at fixed total power before any spatial decomposition. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

def starMass (t : I → ℂ) (J : ℂ) (l : ZMod N) :=
  ∑ n : I → ZMod N, if ∑ i, n i = l then ∏ i, Vperp (t i) J (n i) else 0

theorem star_character (t : I → ℂ) (J : ℂ) (x : ZMod N) :
    (∑ l, starMass t J l * stdAddChar (x*l)) = Wpar (∑ i, t i) J x := by
  calc
    _ = ∑ n : I → ZMod N, (∏ i, Vperp (t i) J (n i)) *
        stdAddChar (x * ∑ i, n i) := by
      simp only [starMass,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp
    _ = ∏ i, ∑ l : ZMod N, Vperp (t i) J l * stdAddChar (x*l) := by
      rw [character_product (fun i l => Vperp (t i) J l) (fun _ => x)]
      simp only [dotProduct,Finset.mul_sum]
    _ = _ := by
      simp only [Vperp_transform,Wpar,Finset.sum_mul,Complex.exp_sum]

theorem star_total (t : I → ℂ) (J : ℂ) (l : ZMod N) :
    starMass t J l = Vperp (∑ i, t i) J l := by
  have he : Fourier.transform N (starMass t J) =
      Fourier.transform N (Vperp (∑ i, t i) J) := by
    funext x
    have hh := (star_character t J (-x)).trans (Vperp_transform (∑ i, t i) J (-x)).symm
    rw [Fourier.transform_apply, Fourier.transform_apply]
    simpa only [neg_mul,mul_comm _ (stdAddChar _),mul_comm x] using
      congrArg ((Real.sqrt N : ℂ)⁻¹ * ·) hh
  rw [← congrFun (Fourier.inverse_transform N (starMass t J)) l, he, Fourier.inverse_transform]

theorem star_mesh (M : ℕ) [NeZero M] (β J : ℝ) (l : ZMod N) :
    starMass (fun _ : ZMod M => (↑(β/M : ℝ) : ℂ)) J l = Vperp β J l := by
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [star_total, Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,mul_div_cancel₀ _ hn]

end
end PolymerGas.Point
