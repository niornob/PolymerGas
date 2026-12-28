import PolymerGas.Duality.LocalExchange
import PolymerGas.Duality.Stabilizers
import PolymerGas.Duality.Observable
import PolymerGas.Duality.Trotter

/-! Termwise duality of the Hamiltonian, with general complex sources. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

theorem exchange_energy {I J A B C E : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (D : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (e : A ≃ C) (f : B ≃ E) (p : ℕ)
    (U : A → Matrix I I ℂ) (V : C → Matrix J J ℂ)
    (L : B → Matrix I I ℂ) (W : E → Matrix J J ℂ)
    (hu : ∀ a, D (average N (U a)) = average N (V (e a)))
    (hl : ∀ b (n : ZMod N), D (L b ^ n.val) = W (f b) ^ (signIndex p N n).val)
    (K : A → ℂ) (g : B → ZMod N → ℂ) :
    D (hamiltonian U L K g) =
      hamiltonian V W (K ∘ e.symm) (signModes p ∘ g ∘ f.symm) := by
  simp only [hamiltonian, map_sub, map_neg, map_sum, map_smul, hu, hl]
  congr 1
  · apply congrArg Neg.neg
    apply Fintype.sum_equiv e
    intro i
    simp
  · apply Fintype.sum_equiv f
    intro i
    apply Fintype.sum_equiv (signIndex p N)
    intro n
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [show signModes p (g i) (signIndex p N n) = g i n from congrFun (signModes_twice p (g i)) n]

namespace SpatialPair

variable {X Y : Cellular (ZMod N)} {p s : ℕ} (P : SpatialPair X Y p s)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g h : X.cell (p+1) → ZMod N → ℂ)

theorem D_average (A : Op N (X.cell (p+1))) :
    P.D (average N A) = average N (P.D A) :=
  BasisMap.exchange_average (fourierBasis (rowLabels P.middle (s+1) N)) (p+1+(s+1)) A

theorem D_Hx : P.D (Hx X p J g) = Hz Y s (P.dualK J) (P.dualH g) := by
  unfold Hx Hz dualK dualH
  apply exchange_energy P.D P.lower P.middle p
  · intro a
    rw [D_average, D_star]
  · exact local_X P.middle p s

theorem D_Hz : P.D (Hz X p K h) = Hx Y s (P.dualJ K) (P.dualG h) := by
  unfold Hx Hz dualJ dualG
  apply exchange_energy P.D P.upper P.middle s
  · intro c
    rw [D_average, D_plaquette]
  · exact local_Z P.middle p s

theorem D_energy : P.D (Hx X p J g + Hz X p K h) =
    Hx Y s (P.dualJ K) (P.dualG h) + Hz Y s (P.dualK J) (P.dualH g) := by
  rw [map_add, D_Hx, D_Hz]
  exact add_comm _ _

end SpatialPair
end
end PolymerGas.Duality
