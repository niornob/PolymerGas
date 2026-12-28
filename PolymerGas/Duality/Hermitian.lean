import PolymerGas.Duality.Measurements
import Mathlib.Analysis.Matrix.Order

/-! The Hermitian source condition and a nonvanishing partition trace. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical ComplexOrder
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

theorem real_modes (g : ZMod N → ℂ) (h : ∀ n, starRingEnd ℂ (g n) = g (-n)) (u : ZMod N) :
    starRingEnd ℂ (modes g u) = modes g u := by
  rw [modes, map_sum]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro n
  rw [map_mul, h]
  change _ * Star.star (ZMod.stdAddChar _) = g (-n) * ZMod.stdAddChar (-n * u)
  rw [phase_star, neg_mul]

theorem Hz_diagonal (K : X.cell (p+1+1) → ℂ) (h : X.cell (p+1) → ZMod N → ℂ) :
    Hz X p K h = diagonal fun u => -score K h (X.d (p+1) u) u := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [Hz_basis, diagonal_mulVec_single, mul_one]
  ext i
  by_cases hi : i = u
  · subst i
    simp
  · simp [hi]

theorem Hz_hermitian (K : X.cell (p+1+1) → ℂ) (h : X.cell (p+1) → ZMod N → ℂ)
    (hK : ∀ c, starRingEnd ℂ (K c) = K c)
    (hh : ∀ i n, starRingEnd ℂ (h i n) = h i (-n)) :
    (Hz X p K h)ᴴ = Hz X p K h := by
  rw [Hz_diagonal, diagonal_conjTranspose]
  congr 1
  funext u
  change starRingEnd ℂ (-score K h (X.d (p+1) u) u) = _
  have hd (x : ZMod N) : starRingEnd ℂ (delta x) = delta x := by unfold delta; split <;> simp
  simp only [score, map_neg, map_add, map_sum, map_mul, hK, hd, real_modes _ (hh _)]

namespace SpatialPair

variable (P : SpatialPair X Y p s)

theorem D_adjoint (A : Op N (X.cell (p+1))) : P.D Aᴴ = (P.D A)ᴴ :=
  P.basis.exchange_adjoint (p+1+(s+1)) A

theorem D_bijective : Function.Bijective P.D :=
  P.basis.exchange_bijective (p+1+(s+1))

include P in
theorem Hx_hermitian (J : X.cell p → ℂ) (g : X.cell (p+1) → ZMod N → ℂ)
    (hJ : ∀ a, starRingEnd ℂ (J a) = J a)
    (hg : ∀ i n, starRingEnd ℂ (g i n) = g i (-n)) :
    (Hx X p J g)ᴴ = Hx X p J g := by
  apply P.D_bijective.injective
  rw [D_adjoint, D_Hx]
  apply Hz_hermitian
  · exact fun _ => hJ _
  · intro i n
    change starRingEnd ℂ (g _ (signIndex p N n)) = g _ (signIndex p N (-n))
    rw [hg]
    exact congrArg (g _) (mul_neg _ _).symm

include P in
theorem hermitian_energy (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g h : X.cell (p+1) → ZMod N → ℂ)
    (hJ : ∀ a, starRingEnd ℂ (J a) = J a) (hK : ∀ c, starRingEnd ℂ (K c) = K c)
    (hg : ∀ i n, starRingEnd ℂ (g i n) = g i (-n))
    (hh : ∀ i n, starRingEnd ℂ (h i n) = h i (-n)) :
    (Hx X p J g + Hz X p K h)ᴴ = Hx X p J g + Hz X p K h := by
  rw [conjTranspose_add, P.Hx_hermitian J g hJ hg, Hz_hermitian K h hK hh]

end SpatialPair

theorem gibbs_ne {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Matrix I I ℂ) (hH : Hᴴ = H) (β : ℝ) :
    trace (NormedSpace.exp ((-(β : ℂ)) • H)) ≠ 0 := by
  let A := (-(β : ℂ) / 2) • H
  have ha : Aᴴ = A := by simp [A, conjTranspose_smul, hH]
  have hs : (-(β : ℂ)) • H = A + A := by
    unfold A
    rw [← add_smul, add_halves]
  rw [hs, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  have he : (NormedSpace.exp A)ᴴ = NormedSpace.exp A := by rw [← Matrix.exp_conjTranspose, ha]
  intro hz
  have hz' : trace ((NormedSpace.exp A)ᴴ * NormedSpace.exp A) = 0 := by rw [he, hz]
  exact (Matrix.isUnit_exp A).ne_zero (trace_conjTranspose_mul_self_eq_zero_iff.mp hz')

end
end PolymerGas.Duality
