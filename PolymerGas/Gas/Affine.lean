import PolymerGas.Gas.Local

/-! Character sums over affine fibers, including composite moduli. -/

namespace PolymerGas.Gas
open Matrix ZMod AddChar
open scoped Classical
noncomputable section

theorem restrict_sum {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p]
    (f : A → ℂ) :
    (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) f

variable {N : ℕ} [NeZero N] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]
  (D : (I → ZMod N) →ₗ[ZMod N] (C → ZMod N))
  (B : (C → ZMod N) →ₗ[ZMod N] (I → ZMod N))
  (duality : ∀ x y, D x ⬝ᵥ y = x ⬝ᵥ B y)

def flatSum (b : I → ZMod N) : ℂ :=
  ∑ x, if D x = 0 then stdAddChar (x ⬝ᵥ b) else 0

theorem full_sum_zero (b : I → ZMod N) (hb : b ≠ 0) :
    ∑ x, stdAddChar (x ⬝ᵥ b) = 0 := by
  have h := Quantum.character_product (fun (_ : I) (_ : ZMod N) => (1 : ℂ)) b
  simp only [one_mul, Finset.prod_const_one, Fourier.character_sum] at h
  simp_rw [dotProduct_comm _ b]
  rw [← h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

include duality in
theorem flatSum_zero (b : I → ZMod N) (hb : b ∉ LinearMap.range B) :
    flatSum D b = 0 := by
  have h (x : I → ZMod N) :
      (if D x = 0 then stdAddChar (x ⬝ᵥ b) else 0) =
        ∑ y, (∏ _ : C, (N : ℂ)⁻¹) * stdAddChar (x ⬝ᵥ (B y + b)) := by
    simp_rw [dotProduct_add, ← duality, map_add_eq_mul, ← mul_assoc, ← Finset.sum_mul,
      Quantum.wave_delta]
    simp
  unfold flatSum
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have hn : B y + b ≠ 0 := by
    intro hy
    apply hb
    exact ⟨-y, by rw [map_neg, eq_neg_of_add_eq_zero_left hy, neg_neg]⟩
  rw [← Finset.mul_sum, full_sum_zero _ hn, mul_zero]

omit [DecidableEq C] in
include duality in
theorem flatSum_image (b : I → ZMod N) (hb : b ∈ LinearMap.range B) :
    flatSum D b = (Nat.card (LinearMap.ker D) : ℂ) := by
  obtain ⟨y, rfl⟩ := hb
  unfold flatSum
  rw [restrict_sum]
  have h (x : {x // D x = 0}) : stdAddChar (x.val ⬝ᵥ B y) = 1 := by
    rw [← duality, x.property, zero_dotProduct, map_zero_eq_one]
  simp_rw [h]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

include duality in
theorem annihilator (b : I → ZMod N) :
    (∀ x, D x = 0 → x ⬝ᵥ b = 0) ↔ b ∈ LinearMap.range B := by
  constructor
  · intro h
    by_contra hb
    have hz := flatSum_zero D B duality b hb
    have he : flatSum D b = flatSum D 0 := by
      apply Finset.sum_congr rfl
      intro x _
      split
      · next hx => rw [h x hx, dotProduct_zero]
      · rfl
    rw [he, flatSum_image D B duality 0 (Submodule.zero_mem _)] at hz
    exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hz
  · rintro ⟨y, rfl⟩ x hx
    rw [← duality, hx, zero_dotProduct]

variable (q : C → ZMod N) (r : I → ZMod N) (m : C → ZMod N) (e : I → ZMod N)

omit [DecidableEq C] in
theorem Xi_empty (hm : m - q ∉ LinearMap.range D) :
    Xi D q r m e = 0 := by
  rw [Xi_fiber]
  exact Finset.sum_eq_zero fun x _ => if_neg fun h => hm ⟨x, h⟩

omit [DecidableEq C] in
theorem Xi_affine (t : I → ZMod N) (ht : D t = m - q) :
    Xi D q r m e = stdAddChar (t ⬝ᵥ (r-e)) * flatSum D (r-e) := by
  rw [Xi_fiber, flatSum, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addLeft t)
  intro x
  rw [show (Equiv.addLeft t) x = t + x from rfl, map_add, ht, add_dotProduct, map_add_eq_mul]
  simp

include duality in
theorem Xi_electric_zero (he : e - r ∉ LinearMap.range B) :
    Xi D q r m e = 0 := by
  by_cases hm : m - q ∈ LinearMap.range D
  · obtain ⟨t, ht⟩ := hm
    have hn : r - e ∉ LinearMap.range B := by
      intro h
      exact he (by simpa using (LinearMap.range B).neg_mem h)
    rw [Xi_affine D q r m e t ht, flatSum_zero D B duality _ hn, mul_zero]
  · exact Xi_empty D q r m e hm

end
end PolymerGas.Gas
