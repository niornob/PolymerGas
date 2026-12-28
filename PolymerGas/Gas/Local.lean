import PolymerGas.Trace.Decorated
import PolymerGas.Quantum.Resolution

/-! Proposition 3.1. Expansion before and after extracting the zero-mode factors. -/

namespace PolymerGas.Gas
open Matrix ZMod AddChar
noncomputable section

variable {N : ℕ} [NeZero N] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

def magnetic (w : ZMod N → ℂ) (m : ZMod N) := w m / w 0

def electric (v : ZMod N → ℂ) (e : ZMod N) :=
  Fourier.transform N v (-e) / Fourier.transform N v 0

def coeff (v : ZMod N → ℂ) (e : ZMod N) :=
  Fourier.transform N v (-e) / (Real.sqrt N : ℂ)

omit [NeZero N] in
theorem magnetic_zero (w : ZMod N → ℂ) (hw : w 0 ≠ 0) : magnetic w 0 = 1 :=
  div_self hw

theorem electric_zero (v : ZMod N → ℂ) (hv : Fourier.transform N v 0 ≠ 0) :
    electric v 0 = 1 := by simp [electric, hv]

theorem electric_raw (v : ZMod N → ℂ) (x : ZMod N) :
    v x = ∑ e, coeff v e * stdAddChar (-x * e) := by
  have h := congrFun (Fourier.inverse_transform N v) x
  rw [Fourier.inverse_apply, Finset.mul_sum] at h
  rw [← h]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro k
  simp only [coeff, Equiv.neg_apply, neg_neg, neg_mul_neg, mul_comm x k]
  ring

theorem coeff_factor (v : ZMod N → ℂ) (hv : Fourier.transform N v 0 ≠ 0) (e : ZMod N) :
    coeff v e = coeff v 0 * electric v e := by
  simp only [coeff, electric, neg_zero]
  field_simp

theorem electric_expansion (v : ZMod N → ℂ) (hv : Fourier.transform N v 0 ≠ 0)
    (x : ZMod N) :
    v x = coeff v 0 * ∑ e, electric v e * stdAddChar (-x * e) := by
  rw [electric_raw v x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [coeff_factor v hv e, mul_assoc]

theorem magnetic_expansion (w : ZMod N → ℂ) (hw : w 0 ≠ 0) (x : ZMod N) :
    w x = w 0 * ∑ m, magnetic w m * Quantum.delta (x - m) := by
  simp [Quantum.delta, sub_eq_zero, magnetic]
  field_simp

variable (D : (I → ZMod N) → (C → ZMod N))
  (W : C → ZMod N → ℂ) (V : I → ZMod N → ℂ)
  (q : C → ZMod N) (r : I → ZMod N)

/-- Magnetic columns are expressed in the primal coordinates given by ϑ. -/
def partition : ℂ :=
  ∑ φ, stdAddChar (φ ⬝ᵥ r) * (∏ c, W c ((D φ + q) c)) * ∏ i, V i (φ i)

def Xi (m : C → ZMod N) (e : I → ZMod N) : ℂ :=
  ∑ φ, stdAddChar (φ ⬝ᵥ (r - e)) * ∏ c, Quantum.delta ((D φ + (q - m)) c)

def prefactor : ℂ := (∏ c, W c 0) * ∏ i, coeff (V i) 0

def wtM (m : C → ZMod N) : ℂ := ∏ c, magnetic (W c) (m c)
def wtE (e : I → ZMod N) : ℂ := ∏ i, electric (V i) (e i)

omit [DecidableEq C] [NeZero N] in
theorem delta_product (a b : C → ZMod N) :
    (∏ c, Quantum.delta ((a - b) c)) = if a = b then 1 else 0 := by
  classical
  by_cases h : a = b
  · simp [h, Quantum.delta]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (sub_ne_zero.mpr hi))

omit [Fintype I] [DecidableEq I] in
theorem magnetic_product (φ : I → ZMod N) :
    (∏ c, W c ((D φ + q) c)) =
      ∑ m : C → ZMod N, (∏ c, W c (m c)) *
        ∏ c, Quantum.delta ((D φ + (q - m)) c) := by
  simp_rw [← add_sub_assoc, delta_product]
  simp

theorem electric_product (φ : I → ZMod N) :
    (∏ i, V i (φ i)) =
      ∑ e : I → ZMod N, (∏ i, coeff (V i) (e i)) * stdAddChar ((-φ) ⬝ᵥ e) := by
  rw [← Quantum.character_product (fun i => coeff (V i)) (-φ)]
  exact Finset.prod_congr rfl fun i _ => electric_raw (V i) (φ i)

/-- The unnormalized defect identity remains valid when a zero mode vanishes. -/
theorem raw_expansion :
    partition D W V q r = ∑ m, ∑ e, (∏ c, W c (m c)) *
      (∏ i, coeff (V i) (e i)) * Xi D q r m e := by
  unfold partition Xi
  simp_rw [magnetic_product D W q, electric_product V, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro φ _
  rw [dotProduct_sub, sub_eq_add_neg (φ ⬝ᵥ r), map_add_eq_mul, neg_dotProduct]
  ring

theorem local_expansion (hw : ∀ c, W c 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    partition D W V q r =
      prefactor W V * ∑ m, ∑ e, wtM W m * wtE V e * Xi D q r m e := by
  rw [raw_expansion]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro e _
  have hW : (∏ c, W c (m c)) = (∏ c, W c 0) * wtM W m := by
    rw [wtM, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ => by
      unfold magnetic
      have := hw c
      field_simp
  have hV : (∏ i, coeff (V i) (e i)) = (∏ i, coeff (V i) 0) * wtE V e := by
    rw [wtE, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => coeff_factor (V i) (hv i) (e i)
  rw [hW, hV, prefactor]
  ring

omit [DecidableEq C] in
theorem Xi_fiber (m : C → ZMod N) (e : I → ZMod N) :
    Xi D q r m e = ∑ φ, if D φ = m - q then stdAddChar (φ ⬝ᵥ (r - e)) else 0 := by
  unfold Xi
  simp_rw [← add_sub_assoc, delta_product, ← eq_sub_iff_add_eq]
  simp

omit [DecidableEq I] [DecidableEq C] in
theorem prefactor_ne_zero (hw : ∀ c, W c 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    prefactor W V ≠ 0 := by
  have hn : 0 < N := NeZero.pos N
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => hw c)
    (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  rw [coeff, neg_zero]
  exact div_ne_zero (hv i) (Complex.ofReal_ne_zero.mpr (by positivity))

open scoped Classical

/-- Reindex the outer sum by the actual dual chains, including the zero chain. -/
theorem dual_expansion {X : Cellular (ZMod N)} (Y : Dual X) (p : ℤ)
    (w : X.cell (p+1) → ZMod N → ℂ) (v : X.cell p → ZMod N → ℂ)
    (b : Y.Col (p+1)) (a : X.Col p)
    (hw : ∀ c, w c 0 ≠ 0) (hv : ∀ i, Fourier.transform N (v i) 0 ≠ 0) :
    partition (X.d p) w v (Y.vartheta (p+1) b) a =
      prefactor w v * ∑ m : Y.Col (p+1), ∑ e : X.Col p,
        wtM w (Y.vartheta (p+1) m) * wtE v e *
          Xi (X.d p) (Y.vartheta (p+1) b) a (Y.vartheta (p+1) m) e := by
  rw [local_expansion _ _ _ _ _ hw hv]
  congr 1
  symm
  exact Fintype.sum_equiv (Y.vartheta (p+1)).toEquiv _ _ fun _ => rfl

/-- Same weights and pairing as the spacetime trace formula. -/
theorem spacetime_partition (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (τ : ℂ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g h : X.cell (p+1) → ZMod N → ℂ)
    (b : Spacetime.Col X (p+1) M) (a : Spacetime.Col X p M) :
    partition (Spacetime.D X p M) (Trace.W X p M τ K g) (Trace.V X p M τ J h) b a =
      ∑ φ, Trace.contribution X p M τ J K g h a b φ := rfl

end
end PolymerGas.Gas
