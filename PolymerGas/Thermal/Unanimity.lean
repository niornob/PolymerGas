import PolymerGas.Thermal.OutcomeFamily
import PolymerGas.Thermal.CyclicAdjoint

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
open scoped MatrixOrder ComplexOrder
variable {I J : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

theorem projection_product (F : J → Matrix I I ℂ) (ha : ∀ i, (F i)ᴴ = F i)
    (hi : ∀ i, F i * F i = F i) (hc : ∀ i j, Commute (F i) (F j)) (l : List J) :
    (l.map F).prod.PosSemidef := by
  have hs (s : List J) : (s.map F).prodᴴ = (s.map F).prod := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons,List.prod_cons,conjTranspose_mul,ha,ih]
      symm
      apply Commute.eq
      apply Commute.list_prod_right
      intro A hA
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hA
      exact hc i k
  have hp := posSemidef_conjTranspose_mul_self (l.map F).prod
  rwa [hs,(fixed_list F hi hc 0 l).1] at hp

theorem agreeing_product (F : J → Matrix I I ℂ) (Q : Matrix I I ℂ)
    (hi : ∀ i, F i * F i = F i) (he : ∀ i j, F i * Q = F j * Q)
    (l : List J) (hn : l ≠ []) (j : J) :
    (l.map F).prod * Q = F j * Q := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc]
    by_cases h : l = []
    · simp [h,he i j]
    · rw [ih h,← he i j,← Matrix.mul_assoc,hi]

variable {b : ℕ} {R : Finset I → Finset I} {Q : Op N I} {T : Fin b → Op N I}

theorem unanimous_psd (ht : ReadingFamily R Q T) (j : ZMod N) :
    (joint T (fun _ => j)).PosSemidef :=
  projection_product (fun i => spectral (T i) j)
    (fun i => spectral_adjoint (ht.1 i).2 (ht.1 i).1 j)
    (fun i => spectral_idem (ht.1 i).2 j)
    (fun i l => spectral_commute (ht.2.1 i l) j j) _

theorem unanimous_on_test (ht : ReadingFamily R Q T) (i : Fin b) :
    (∑ j : ZMod N, joint T (fun _ => j)) * Q = Q := by
  have hn : (Finset.univ : Finset (Fin b)).toList ≠ [] := by
    have hi : i ∈ (Finset.univ : Finset (Fin b)).toList := by simp
    intro hh
    simp [hh] at hi
  have hh (j : ZMod N) : joint T (fun _ => j) * Q = spectral (T i) j * Q :=
    agreeing_product (fun k => spectral (T k) j) Q (fun k => spectral_idem (ht.1 k).2 j)
      (fun k l => family_agreement ht k l j) _ hn i
  rw [Finset.sum_mul]
  simp only [hh,← Finset.sum_mul,spectral_total,one_mul]

end
end PolymerGas.Thermal
