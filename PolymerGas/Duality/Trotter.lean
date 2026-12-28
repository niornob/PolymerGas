import PolymerGas.Duality.Factors
import PolymerGas.Duality.Weights
import PolymerGas.Duality.Pair
import PolymerGas.Duality.Transport

/-! Theorem 5.2. The paired Trotter sums agree before normalization. -/

namespace PolymerGas.Duality.SpatialPair
open Gas Spacetime Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (M : ℕ) [NeZero M] (τ : ℂ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g h : X.cell (p+1) → ZMod N → ℂ)

def dualJ := K ∘ P.upper.symm
def dualK := J ∘ P.lower.symm
def dualG := signModes s ∘ h ∘ P.middle.symm
def dualH := signModes p ∘ g ∘ P.middle.symm

omit [NeZero M] in
theorem field_weight (i : Cell X p M) (x : ZMod N) :
    reflected (Trace.V X p M τ J h) i x = factor N X p M i *
      Trace.W Y s M τ (P.dualK J) (P.dualG h) (P.fieldPair M i) x := by
  rcases i with ⟨n,b⟩ | ⟨n,a⟩
  · change Fourier.transform N (Vpar τ (h b)) (-x) =
      (Real.sqrt N : ℂ) * Wperp s τ (signModes s (h (P.middle.symm (P.middle b)))) x
    rw [Equiv.symm_apply_apply, Vpar_dual]
  · change Fourier.transform N (Vperp τ (J a)) (-x) =
      (Real.sqrt N : ℂ)⁻¹ * Wpar τ (J (P.lower.symm (P.lower a))) x
    rw [Equiv.symm_apply_apply, Vperp_dual]

omit [NeZero M] in
theorem flux_weight (i : Cell X (p+1) M) (x : ZMod N) :
    forward (Trace.W X p M τ K g) i x = factor N X (p+1) M i *
      Trace.V Y s M τ (P.dualJ K) (P.dualH g) (P.fluxPair M i) x := by
  rcases i with ⟨n,c⟩ | ⟨n,b⟩
  · change Fourier.transform N (Wpar τ (K c)) x =
      (Real.sqrt N : ℂ) * Vperp τ (K (P.upper.symm (P.upper c))) x
    rw [Equiv.symm_apply_apply, Wpar_dual]
  · change Fourier.transform N (Wperp p τ (g b)) x =
      (Real.sqrt N : ℂ)⁻¹ * Vpar τ (signModes p (g (P.middle.symm (P.middle b)))) x
    rw [Equiv.symm_apply_apply, Wperp_dual]

private theorem cancel_scale {a b x y z : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x / a = z / b) (hz : z = b / a * y) : x = y := by
  rw [hz, div_mul_eq_mul_div, mul_comm b, div_right_comm, mul_div_cancel_right₀ _ hb] at h
  exact (div_left_inj' ha).mp h

/-- The magnetic background is given in dual coordinates, the electric
background in primal coordinates. The two sides use the same time step. -/
theorem trotter (q : Col Y s M) (r : Col X p M) :
    partition ((product X M).d p) (Trace.W X p M τ K g) (Trace.V X p M τ J h)
      (q ∘ P.fluxPair M) r =
    partition ((product Y M).d s) (Trace.W Y s M τ (P.dualK J) (P.dualG h))
      (Trace.V Y s M τ (P.dualJ K) (P.dualH g)) (r ∘ (P.fieldPair M).symm) q := by
  have he := transport_raw (X := product X M) (Y := product Y M) (p := p) (s := s)
    (P.fieldPair M) (P.fluxPair M) (P.product_incidence M) (Trace.W X p M τ K g)
    (Trace.V X p M τ J h) q r
  letI : DecidableEq (Cell Y s M) := fun _ _ => Classical.propDecidable _
  have hz := extract_factors (P.fieldPair M) (P.fluxPair M) ((product Y M).d s)
    (Trace.W X p M τ K g) (Trace.V X p M τ J h)
    (Trace.W Y s M τ (P.dualK J) (P.dualG h)) (Trace.V Y s M τ (P.dualJ K) (P.dualH g))
    (factor N X p M) (factor N X (p+1) M) (P.field_weight M τ J h) (P.flux_weight M τ K g)
    (r ∘ (P.fieldPair M).symm) q
  rw [dual_normalization] at hz
  exact cancel_scale (scale_ne N (Cell X p M)) (scale_ne N (Cell X (p+1) M)) he hz

end
end PolymerGas.Duality.SpatialPair
