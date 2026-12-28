import PolymerGas.Duality.Observable
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Products of commuting spectral observables are unaffected by
order reversal and by the enumeration of cells. -/
namespace PolymerGas.Duality
open Matrix Quantum
noncomputable section

variable {I J A C : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] [Fintype C] {N : ℕ} [NeZero N]

theorem spectral_commute {U V : Matrix I I ℂ} (h : Commute U V) (j k : ZMod N) :
    Commute (spectral U j) (spectral V k) := by
  unfold spectral
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro m _
  apply Commute.sum_right
  intro n _
  exact ((h.pow_pow _ _).smul_left _).smul_right _

theorem twist_commute {U V : Matrix I I ℂ} (h : Commute U V) (τ K L : ℂ) (j k : ZMod N) :
    Commute (twist U τ K j) (twist V τ L k) := by
  unfold twist
  apply Commute.sum_left
  intro m _
  apply Commute.sum_right
  intro n _
  exact ((spectral_commute h m n).smul_left _).smul_right _

def joint (U : A → Matrix I I ℂ) (j : A → ZMod N) : Matrix I I ℂ :=
  (Finset.univ.toList.map fun i => spectral (U i) (j i)).prod

namespace BasisMap

variable (B : BasisMap I J) (d : ℕ) (e : A ≃ C)
    (F : A → Matrix I I ℂ) (G : C → Matrix J J ℂ)

theorem exchange_prod (hf : ∀ i, B.exchange d (F i) = G (e i))
    (hg : ∀ i j, Commute (G i) (G j)) :
    B.exchange d (Finset.univ.toList.map F).prod = (Finset.univ.toList.map G).prod := by
  have he (l : List A) : B.exchange d (l.map F).prod = ((l.map e).map G).prod := by
    induction l with
    | nil => simp [exchange_one]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, exchange_mul, hf, ih, List.map_cons,
        List.map_cons, List.prod_cons]
      split
      · rfl
      · symm
        apply Commute.eq
        apply Commute.list_prod_right
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact hg _ _
  rw [he]
  have hp : (Finset.univ.toList.map e).Perm Finset.univ.toList := by
    apply (List.perm_ext_iff_of_nodup (Finset.univ.nodup_toList.map e.injective)
      Finset.univ.nodup_toList).mpr
    intro i
    simp [e.surjective i]
  exact (hp.map G).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall hg))

theorem exchange_joint (hf : ∀ i, B.exchange d (F i) = G (e i))
    (hg : ∀ i j, Commute (G i) (G j)) (j : A → ZMod N) :
    B.exchange d (joint F j) = joint G (j ∘ e.symm) := by
  unfold joint
  apply B.exchange_prod d e
  · intro i
    simp only [exchange_spectral, hf, Function.comp_apply, Equiv.symm_apply_apply]
  · intro i k
    exact spectral_commute (hg i k) _ _

theorem exchange_twists (hf : ∀ i, B.exchange d (F i) = G (e i))
    (hg : ∀ i j, Commute (G i) (G j)) (τ : ℂ) (K : A → ℂ) (j : A → ZMod N) :
    B.exchange d (twists F τ K j) = twists G τ (K ∘ e.symm) (j ∘ e.symm) := by
  unfold twists
  apply B.exchange_prod d e
  · intro i
    simp only [exchange_twist, hf, Function.comp_apply, Equiv.symm_apply_apply]
  · intro i k
    exact twist_commute (hg i k) _ _ _ _ _

end BasisMap
end
end PolymerGas.Duality
