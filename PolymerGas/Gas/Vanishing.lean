import PolymerGas.Trace.Gas

/-! A nontrivial spatial electric class can make the partition function vanish.
Translate the field by a flat column, constant across all time slices. -/

namespace PolymerGas.Gas
open Spacetime Matrix ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

theorem partition_zero {I C : Type} [Fintype I] [Fintype C]
    (D : (I → ZMod N) →ₗ[ZMod N] (C → ZMod N))
    (W : C → ZMod N → ℂ) (V : I → ZMod N → ℂ) (q : C → ZMod N) (r z : I → ZMod N)
    (hz : D z = 0) (hV : ∀ i x, V i (z i + x) = V i x) (hr : z ⬝ᵥ r ≠ 0) :
    partition D W V q r = 0 := by
  have hn : stdAddChar (z ⬝ᵥ r) ≠ 1 := by
    rw [← (stdAddChar (N := N)).map_zero_eq_one]
    exact fun he => hr (injective_stdAddChar he)
  have he : stdAddChar (z ⬝ᵥ r) * partition D W V q r = partition D W V q r := by
    rw [partition, Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft z)
    intro x
    rw [show (Equiv.addLeft z) x = z + x from rfl, map_add, hz, zero_add,
      add_dotProduct, map_add_eq_mul]
    simp only [Pi.add_apply, hV, mul_assoc]
  exact (mul_eq_zero.mp (show (stdAddChar (z ⬝ᵥ r) - 1) * partition D W V q r = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

variable (X : Cellular (ZMod N)) (p : ℤ) (M : ℕ) [NeZero M]

def spatialPart (r : Col X p M) : X.Col (p+1) :=
  fun i => ∑ n : ZMod M, r (.inl (n,i))

omit [NeZero N] in
theorem spatialPart_electric (ν : X.Col (p+1)) (α : X.Col p) :
    spatialPart X p M (Spacetime.electric X p M ν α) = ν := by
  funext i
  change (∑ n : ZMod M, atCut M ν n i) = ν i
  simp [atCut, ite_apply]

theorem spatial_zero (W : Cell X (p+1) M → ZMod N → ℂ) (V : Cell X p M → ZMod N → ℂ)
    (q : Col X (p+1) M) (r : Col X p M)
    (hc : ∀ i x, V (.inl i) x = V (.inl i) 0)
    (hr : spatialPart X p M r ∉ LinearMap.range (X.boundary (p+1))) :
    partition ((product X M).d p) W V q r = 0 := by
  rw [← annihilator _ _ (X.stokes (p+1))] at hr
  push Not at hr
  obtain ⟨z, hz, hn⟩ := hr
  let u := assemble X p M (fun _ => z, fun _ => 0)
  apply partition_zero _ _ _ _ _ u
  · refine (product_d X M p u).trans ?_
    funext c
    rcases c with ⟨n,i⟩ | ⟨n,i⟩
    · exact congrFun hz i
    · change X.d p 0 i + (-1 : ZMod N) ^ (p+1).natAbs * (z i - z i) = 0
      simp
  · rintro (i | i) x
    · exact (hc i _).trans (hc i _).symm
    · change V (.inr i) (0 + x) = V (.inr i) x
      rw [zero_add]
  · change u ⬝ᵥ r ≠ 0
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    change (∑ n : ZMod M, ∑ i, z i * r (.inl (n,i))) +
      (∑ n : ZMod M, ∑ i, 0 * r (.inr (n,i))) ≠ 0
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_comm]
    simpa only [dotProduct, spatialPart, Finset.mul_sum] using hn

/-- At zero horizontal source the vanishing occurs already before normalization. -/
theorem zero_source (d : ℕ) (τ : ℂ) (J : X.cell d → ℂ)
    (W : Cell X (d+1) M → ZMod N → ℂ)
    (q : Col X (d+1) M) (r : Col X d M)
    (hr : spatialPart X d M r ∉ LinearMap.range (X.boundary (d+1))) :
    partition ((product X M).d d) W (Trace.V X d M τ J 0) q r = 0 := by
  apply spatial_zero X d M _ _ q r _ hr
  intro i x
  simp [Trace.V, Quantum.Vpar, Quantum.modes]

omit [NeZero M] in
theorem zero_source_denominators (d : ℕ) (τ : ℂ) (J : X.cell d → ℂ)
    (K : X.cell (d+1+1) → ℂ) :
    (∀ i, Trace.W X d M τ K 0 i 0 ≠ 0) ∧
    (∀ i, Fourier.transform N (Trace.V X d M τ J 0 i) 0 ≠ 0) := by
  constructor
  · rintro (i | i)
    · exact Complex.exp_ne_zero _
    · simp [Trace.W, Quantum.Wperp, Quantum.modes, NeZero.ne (N : ℂ)]
  · have hn : (Real.sqrt N : ℂ) ≠ 0 := by
      have hN := NeZero.pos N
      exact_mod_cast (show Real.sqrt N ≠ 0 by positivity)
    rintro (i | i)
    · simp [Trace.V, Quantum.Vpar, Quantum.modes, Fourier.transform_apply, hn, NeZero.ne (N : ℂ)]
    · have h := Quantum.Vperp_transform τ (J i.2) (0 : ZMod N)
      simp only [zero_mul, map_zero_eq_one, mul_one] at h
      rw [Fourier.transform_apply]
      simp only [Trace.V, Sum.elim_inr, mul_zero, neg_zero, map_zero_eq_one, one_mul, h]
      exact mul_ne_zero (inv_ne_zero hn) (Complex.exp_ne_zero _)

/-- The example after Proposition 4.1. Here d = 0 represents spatial degree one. -/
theorem normalized_zero_source (d : ℕ) (τ : ℂ) (J : X.cell d → ℂ)
    (K : X.cell (d+1+1) → ℂ) (r : Col X d M)
    (hr : spatialPart X d M r ∉ LinearMap.range (X.boundary (d+1))) :
    closedSum (productDual X M) d 0 r (Trace.W X d M τ K 0) (Trace.V X d M τ J 0) = 0 := by
  obtain ⟨hw, hv⟩ := zero_source_denominators X M d τ J K
  rw [← closed_at _ _ _ _ _ _ hw hv, zero_source X M d τ J _ _ r hr, zero_div]

end
end PolymerGas.Gas
