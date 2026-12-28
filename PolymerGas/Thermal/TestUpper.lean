import PolymerGas.Thermal.Unanimity
import PolymerGas.Thermal.OutcomeBound

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {N b : ℕ} [NeZero N]

theorem fixed_projection_le {A Q : Matrix I I ℂ} (ha : A.PosSemidef)
    (hq : Qᴴ = Q) (hi : Q * Q = Q) (he : A * Q = Q) : Q ≤ A := by
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,ha.1.eq,hq] at hh
  have hp := ha.mul_mul_conjTranspose_same (1-Q)
  rw [conjTranspose_sub,conjTranspose_one,hq,sub_mul,one_mul,hh,mul_sub,
    mul_one,sub_mul,he,hi,sub_self,sub_zero] at hp
  exact Matrix.le_iff.mpr hp

variable {R : Finset I → Finset I} {Q ρ : Op N I}

theorem unanimous_dominates {T : Fin (b+1) → Op N I} (ht : ReadingFamily R Q T)
    (hq : Qᴴ = Q) (hi : Q * Q = Q) :
    Q ≤ ∑ j : ZMod N, joint T (fun _ => j) := by
  apply fixed_projection_le _ hq hi (unanimous_on_test ht 0)
  exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ => (unanimous_psd ht j).nonneg)

/-- The needed consequence of independent measurements. The next step is
to derive this factorization for a single circuit with product input. -/
def IndependentOutcomes (n : ℕ) (R : Finset I → Finset I) (ρ : Op N I) : Prop :=
  ∀ (T : Fin n → Op N I) (S : Fin n → Finset I),
    (∀ i, (T i)ᴴ * T i = 1 ∧ T i ^ N = 1) →
    (∀ i, ∀ j : ZMod N, OnSites (S i) (spectral (T i) j)) →
    (∀ i l, i ≠ l → Disjoint (R (S i)) (R (S l))) →
    ∀ j : ZMod N, (trace (joint T (fun _ => j) * ρ)).re =
      ∏ i, outcomeProb ρ (T i) j

theorem test_upper (hρ : Density ρ) (hq : Qᴴ = Q) (hi : Q * Q = Q)
    (hp : HasReadings (b+1) R Q) (hind : IndependentOutcomes (b+1) R ρ) :
    (trace (Q * ρ)).re ≤ outcomeCap N ^ b := by
  obtain ⟨T,ht,hh⟩ := bounded_family hp hρ
  obtain ⟨S,hs,hd⟩ := family_support ht
  have hu := unanimous_dominates ht hq hi
  have he := Pressure.trace_pair_nonneg (Matrix.le_iff.mp hu) hρ.1
  rw [sub_mul,trace_sub,Finset.sum_mul,Matrix.trace_sum] at he
  have hb := (Complex.nonneg_iff.mp he).1
  rw [Complex.sub_re,Complex.re_sum] at hb
  simp only [hind T S ht.1 hs hd] at hb
  exact (sub_nonneg.mp hb).trans (unanimous_sum ht hρ hh)

end
end PolymerGas.Thermal
