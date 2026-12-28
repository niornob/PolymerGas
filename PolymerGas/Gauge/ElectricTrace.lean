import PolymerGas.Gauge.SpatialTwist

/-! Under the even-dimensional operator duality the order of the four
transfer factors reverses. The two diagonal magnetic factors commute. -/
namespace PolymerGas.Gauge
open Matrix Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (τ : ℂ) (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

theorem um_commute (ξ : X.Col (p+1+1)) :
    NormedSpace.exp ((-τ) • Hz X p K 0) * Um X p τ K ξ =
      Um X p τ K ξ * NormedSpace.exp ((-τ) • Hz X p K 0) := by
  apply Matrix.ext_of_mulVec_single
  intro φ
  have he := exp_mulVec ((-τ) • Hz X p K 0) (Pi.single φ 1)
    (τ * score K 0 (X.d (p+1) φ) φ)
    (by rw [smul_mulVec, Hz_basis, smul_smul, neg_mul_neg])
  rw [← mulVec_mulVec, ← mulVec_mulVec, Um,
    twists_eigen _ _ _ _ _ ξ (fun c => plaquette_basis p c φ), he,
    mulVec_smul, mulVec_smul, he,
    twists_eigen _ _ _ _ _ ξ (fun c => plaquette_basis p c φ),
    smul_smul, smul_smul, mul_comm]

def electricStep (X : Cellular (ZMod N)) (p : ℕ) (J : X.cell p → ℂ)
    (K : X.cell (p+1+1) → ℂ) (α : X.Col p) (τ : ℂ) :=
  Um X p τ K 0 * NormedSpace.exp ((-τ) • Hz X p K 0) *
    Ue X p τ J α * NormedSpace.exp ((-τ) • Hx X p J 0)

variable (hd : (p+1+(s+1))%2 = 0)
include hd in
theorem electric_step_dual (α : X.Col p) :
    P.D (electricStep X p J K α τ) =
      twistedStep Y s (P.dualJ K) (P.dualK J) (α ∘ P.lower.symm) τ := by
  have he (A : Op N (X.cell (p+1))) :
      P.D (NormedSpace.exp A) = NormedSpace.exp (P.D A) :=
    P.basis.exchange_exp (p+1+(s+1)) A
  simp only [electricStep, P.D_mul, hd, zero_ne_one, if_false, he, map_smul,
    P.D_Hx, P.D_Hz, P.D_Ue, P.D_Um]
  change NormedSpace.exp ((-τ) • Hz Y s (P.dualK J) 0) *
    (Um Y s τ (P.dualK J) (α ∘ P.lower.symm) *
      (NormedSpace.exp ((-τ) • Hx Y s (P.dualJ K) 0) * Ue Y s τ (P.dualJ K) 0)) = _
  rw [twistedStep, electric_zero, mul_one, mul_one, ← mul_assoc, um_commute]

variable (M : ℕ) [NeZero M] (j β : ℝ) (L : X.cell (p+1+1) → ℝ)

def electricTrace (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M] (j β : ℝ)
    (L : X.cell (p+1+1) → ℝ) (α : X.Col p) :=
  trace (electricStep X p (fun _ => j) (fun c => L c) α ((β : ℂ) / M) ^ M)

include hd in
theorem electric_trace_dual (α : X.Col p) :
    electricTrace X p M j β L α =
      twistTrace Y s M (L ∘ P.upper.symm) β j (α ∘ P.lower.symm) := by
  have he (A : Op N (X.cell (p+1))) : trace (A ^ M) = trace (P.D A ^ M) := by
    rw [← P.basis.exchange_trace (p+1+(s+1)) (A ^ M), BasisMap.exchange_pow]
    rfl
  rw [electricTrace, he, electric_step_dual P _ _ _ hd]
  rfl

include hd in
theorem electric_ratio (α : X.Col p) :
    electricTrace X p M j β L α / electricTrace X p M j β L 0 =
      (ratio (β*j) Y s (α ∘ P.lower.symm) : ℂ) := by
  rw [electric_trace_dual P hd, electric_trace_dual P hd]
  exact trace_ratio Y s M (L ∘ P.upper.symm) β j (α ∘ P.lower.symm)

end
end PolymerGas.Gauge
