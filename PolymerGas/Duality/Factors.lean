import PolymerGas.Duality.Raw

/-! Scale products for the four local Fourier identities. All factors are
extracted multiplicatively, so individual cell weights may vanish. -/

namespace PolymerGas.Duality
open Gas Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I C I' C' : Type} [Fintype I] [Fintype C]
    [Fintype I'] [Fintype C'] [DecidableEq I']

theorem extract_factors (e : I ≃ C') (f : C ≃ I')
    (D : (I' → ZMod N) → C' → ZMod N) (W : C → ZMod N → ℂ) (V : I → ZMod N → ℂ)
    (w : C' → ZMod N → ℂ) (v : I' → ZMod N → ℂ)
    (a : I → ℂ) (b : C → ℂ)
    (hw : ∀ i x, reflected V i x = a i * w (e i) x)
    (hv : ∀ j x, forward W j x = b j * v (f j) x)
    (q : C' → ZMod N) (r : I' → ZMod N) :
    partition D (reflected V ∘ e.symm) (forward W ∘ f.symm) q r =
      (∏ i, a i) * (∏ j, b j) * partition D w v q r := by
  rw [partition, partition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have ha (i : C') (z) : (reflected V ∘ e.symm) i z = a (e.symm i) * w i z := by
    rw [Function.comp_apply, hw, Equiv.apply_symm_apply]
  have hb (j : I') (z) : (forward W ∘ f.symm) j z = b (f.symm j) * v j z := by
    rw [Function.comp_apply, hv, Equiv.apply_symm_apply]
  simp_rw [ha, hb, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp e.symm a, Equiv.prod_comp f.symm b]
  ring

variable (N : ℕ) (X : Cellular (ZMod N)) (p : ℤ) (M : ℕ) [NeZero M]

def factor : Cell X p M → ℂ :=
  Sum.elim (fun _ => (Real.sqrt N : ℂ)) (fun _ => (Real.sqrt N : ℂ)⁻¹)

theorem factor_prod :
    (∏ i, factor N X p M i) =
      scale N (ZMod M × X.cell (p+1)) / scale N (ZMod M × X.cell p) := by
  rw [Fintype.prod_sum_type]
  simp only [factor, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    inv_pow, scale, div_eq_mul_inv]

theorem scale_cell :
    scale N (Cell X p M) =
      scale N (ZMod M × X.cell (p+1)) * scale N (ZMod M × X.cell p) := by
  rw [scale, Fintype.card_sum, pow_add]
  rfl

theorem dual_normalization [NeZero N] :
    (∏ i, factor N X p M i) * (∏ j, factor N X (p+1) M j) =
      scale N (Cell X (p+1) M) / scale N (Cell X p M) := by
  rw [factor_prod, factor_prod, scale_cell, scale_cell]
  have hm := scale_ne N (ZMod M × X.cell (p+1))
  have hl := scale_ne N (ZMod M × X.cell p)
  field_simp

end
end PolymerGas.Duality
