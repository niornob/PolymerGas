import PolymerGas.Gauge.Events
import PolymerGas.Gauge.Defects

/-! Each label in the translated coboundary group has the same multiplicity. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)
    (ξ : X.Col (p+1+1))

def classSum := ∑ b : LinearMap.range (X.d (p+1)),
  Real.exp (-t * Cubical.mass (ξ + b.val))

theorem sum_labels (f : X.Col (p+1+1) → ℝ) :
    (∑ φ, f (X.d (p+1) φ)) =
    (Nat.card (LinearMap.ker (X.d (p+1))) : ℝ) *
      ∑ b : LinearMap.range (X.d (p+1)), f b.val := by
  let d := (X.d (p+1)).toAddMonoidHom
  have he (φ : X.Col (p+1)) :
      f (X.d (p+1) φ) = ∑ b : LinearMap.range (X.d (p+1)),
        if d φ = b.val then f b.val else 0 := by
    let a : LinearMap.range (X.d (p+1)) := ⟨_,LinearMap.mem_range_self _ φ⟩
    rw [Finset.sum_eq_single a]
    · rw [if_pos (show d φ = a.val from rfl)]
    · intro b _ hb
      exact if_neg fun h => hb (Subtype.ext h.symm)
    · simp
  conv_lhs => arg 2; ext φ; rw [he φ]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun φ => d φ = b.val) (by simp),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    card_fiber, if_pos (show b.val ∈ d.range from b.property)]
  rfl

theorem class_factor :
    shiftedZ t X p ξ =
      ((Nat.card (LinearMap.ker (X.d (p+1))) : ℝ) *
        Real.exp (t * Fintype.card (X.cell (p+1+1)))) * classSum t X p ξ := by
  rw [shiftedZ, sum_labels X p (fun b => weight X p (fun _ => 1) t (b + ξ)),
    mul_assoc, classSum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [uniform_weight, mul_one, mul_one, add_comm b.val]

theorem class_ratio : ratio t X p ξ = classSum t X p ξ / classSum t X p 0 := by
  have hu : Z X p (fun _ => 1) t = shiftedZ t X p 0 := by simp only [Z, shiftedZ, add_zero]
  have hk : 0 < Nat.card (LinearMap.ker (X.d (p+1))) := Nat.card_pos
  rw [ratio, hu, class_factor, class_factor, mul_div_mul_left _ _
    (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Real.exp_pos _).ne')]

end
end PolymerGas.Gauge
