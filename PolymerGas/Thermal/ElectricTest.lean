import PolymerGas.Thermal.EventFourier
import PolymerGas.Duality.JointBasis

namespace PolymerGas.Thermal
open Matrix ZMod AddChar Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (A : X.cell p → ZMod N → ℂ) (B : X.cell (p+1+1) → ZMod N → ℂ)

def electricTest : Op N (X.cell (p+1)) :=
  ∑ a : X.Col p, (∏ i, A i (a i)) • electricOutcome X p a

theorem test_wave (j : X.Col (p+1)) :
    electricTest X p A *ᵥ wave j = (∏ i, A i (starLabel X p j i)) • wave j := by
  simp [electricTest,sum_mulVec,smul_mulVec,electric_wave,smul_ite]

theorem test_kernel (s t : X.Col (p+1)) :
    electricTest X p A s t =
      ∑ n : X.Col p, (∏ i, eventCoeff (A i) (n i)) *
        ∏ b, Wperp p 0 (fun _ => 0) (X.d p n b + (-1 : ZMod N) ^ (p+1) * (t b - s b)) := by
  rw [wave_kernel _ _ (test_wave X p A)]
  have he (j : X.Col (p+1)) :
      (∏ i, A i (starLabel X p j i)) =
        ∑ n : X.Col p, (∏ i, eventCoeff (A i) (n i)) * stdAddChar (starLabel X p j ⬝ᵥ n) := by
    rw [← character_product (fun i => eventCoeff (A i))]
    simp_rw [coeff_sum]
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  change _ = _ * ∏ b, Wperp p 0 (fun _ => 0)
    (X.d p n b + (-1 : ZMod N) ^ (p+1) * ((t-s) b))
  rw [source_factor p 0 (fun _ _ => 0),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold starLabel
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,X.stokes,
    dotProduct_comm n (X.boundary p j),map_add_eq_mul]
  simp only [Vpar,zero_mul,Complex.exp_zero,Finset.prod_const_one]
  ring

theorem test_single (a : X.Col p) :
    electricTest X p (fun i j => if j = a i then 1 else 0) = electricOutcome X p a := by
  unfold electricTest
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hz : (∏ k, if b k = a k then (1:ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hz,zero_smul]
  · simp

end
end PolymerGas.Thermal
