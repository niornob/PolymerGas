import PolymerGas.Quantum.Logicals

/-! Characterize code vectors in the computational basis. -/

namespace PolymerGas.Cubical
open Matrix ZMod Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (Y : Dual X) (p : ℕ)

theorem shift_at {I : Type} [Fintype I] [DecidableEq I] (a : I → ZMod N)
    (v : (I → ZMod N) → ℂ) (s : I → ZMod N) :
    (shift a *ᵥ v) (s + a) = v s := by
  simp [mulVec, dotProduct, shift]

theorem plaquette_at (X : Cellular (ZMod N)) (c : X.cell (p+1+1))
    (v : State X p) (s : X.Col (p+1)) :
    (plaquette X p c *ᵥ v) s = stdAddChar (X.d (p+1) s c) * v s := by
  rw [plaquette, clock, mulVec_diagonal, ← X.stokes, dotProduct_single_one]

include Y in
theorem code_iff (v : State X p) :
    v ∈ code X p ↔
      (∀ s, X.d (p+1) s ≠ 0 → v s = 0) ∧ (∀ s g, v (s + X.d p g) = v s) := by
  constructor
  · intro hv
    constructor
    · intro s hs
      obtain ⟨c, hc⟩ := Function.ne_iff.mp hs
      have he := congrFun (hv.2 c) s
      rw [plaquette_at] at he
      by_contra hn
      have h : stdAddChar (X.d (p+1) s c) = 1 :=
        mul_right_cancel₀ hn (he.trans (one_mul _).symm)
      rw [← (stdAddChar (N := N)).map_zero_eq_one] at h
      exact hc (injective_stdAddChar h)
    · intro s g
      let e := (-1 : ZMod N)^(p+1)
      have he : e * e = 1 := by unfold e; rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      have h := thooft_fixed p Y ((Y.vartheta p).symm (e • g)) hv
      unfold thooft at h
      rw [← Y.map_boundary, LinearEquiv.apply_symm_apply, map_smul, smul_smul, he,
        one_smul] at h
      exact (congrFun h (s + X.d p g)).symm.trans (shift_at _ _ _)
  · rintro ⟨hz, hg⟩
    constructor
    · intro a
      let e := (-1 : ZMod N)^(p+1)
      let g : X.Col p := e • (Pi.single a 1 : X.Col p)
      have he : star X p a = shift (X.d p g) := by
        unfold g e
        rw [Quantum.star, map_smul]
      rw [he]
      funext t
      obtain ⟨s,rfl⟩ := (Equiv.addRight (X.d p g)).surjective t
      change (shift (X.d p g) *ᵥ v) (s + X.d p g) = v (s + X.d p g)
      rw [shift_at, hg]
    · intro c
      funext s
      rw [plaquette_at]
      by_cases h : X.d (p+1) s = 0
      · simp [h]
      · simp [hz s h]

end
end PolymerGas.Cubical
