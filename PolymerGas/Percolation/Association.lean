import PolymerGas.Percolation.Columns
import PolymerGas.Percolation.Rank
import PolymerGas.Percolation.Odds
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Submodularity of the column rank and positive association.
At an intersection we need only the inclusion of spans. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)
    (y z : OpenSet X p)

theorem openRank_submodular :
    openRank X p (y ⊔ z) + openRank X p (y ⊓ z) ≤ openRank X p y + openRank X p z := by
  have he (a : OpenSet X p) :
      openRank X p a = Module.finrank (ZMod N) (columnSpace X p a) :=
    congrArg (fun S : Submodule (ZMod N) (X.Col (p+1)) => Module.finrank (ZMod N) S)
      (columnSpace_eq_range X p a).symm
  rw [he, he, he, he, columnSpace_sup,
    ← Submodule.finrank_sup_add_finrank_inf_eq (columnSpace X p y) (columnSpace X p z)]
  exact Nat.add_le_add_left (Submodule.finrank_mono
    (le_inf (columnSpace_mono X p inf_le_left) (columnSpace_mono X p inf_le_right))) _

theorem betti_supermodular :
    betti X p y + betti X p z ≤ betti X p (y ⊓ z) + betti X p (y ⊔ z) := by
  have := openRank_submodular X p y z
  have hy := betti_add_openRank X p y
  have hz := betti_add_openRank X p z
  have hi := betti_add_openRank X p (y ⊓ z)
  have hs := betti_add_openRank X p (y ⊔ z)
  omega

omit [Fact N.Prime] in
theorem openCount_modular :
    openCount X p y + openCount X p z = openCount X p (y ⊓ z) + openCount X p (y ⊔ z) := by
  unfold openCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Pi.inf_apply, Pi.sup_apply]
  cases y c <;> cases z c <;> rfl

theorem oddsWeight_lattice (u : ℝ) :
    oddsWeight u X p y * oddsWeight u X p z ≤
      oddsWeight u X p (y ⊓ z) * oddsWeight u X p (y ⊔ z) := by
  unfold oddsWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp (u * openCount X p (y ⊓ z))),
    ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add,
    openCount_modular, ← pow_add, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : N.Prime).one_le)
      (betti_supermodular X p y z)) (Real.exp_pos _).le

theorem oddsLaw_lattice (u : ℝ) :
    oddsLaw u X p y * oddsLaw u X p z ≤
      oddsLaw u X p (y ⊓ z) * oddsLaw u X p (y ⊔ z) := by
  unfold oddsLaw
  rw [div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (oddsWeight_lattice X p y z u) (mul_self_nonneg _)

theorem oddsLaw_fkg (u : ℝ) (f g : OpenSet X p → ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hfm : Monotone f) (hgm : Monotone g) :
    (∑ a, oddsLaw u X p a * f a) * (∑ a, oddsLaw u X p a * g a) ≤
      ∑ a, oddsLaw u X p a * (f a * g a) := by
  simpa only [oddsLaw_total, one_mul] using
    fkg f g (oddsLaw u X p) (fun a => (oddsLaw_pos u X p a).le) hf hg hfm hgm
      (fun a b => oddsLaw_lattice X p a b u)

end
end PolymerGas.Gauge
