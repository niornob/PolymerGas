import PolymerGas.Cubical.Decompose
import PolymerGas.Gas.Affine

/-! The finite character annihilator identifies boundaries over ℤ/N
without field assumptions. The coordinate periods determine homology. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero N] [NeZero L] {p : ℤ}

theorem periods_zero (z : ((torus (ZMod N) d L).presentation p).Cycle)
    (hz : periods (ZMod N) d L p (((torus (ZMod N) d L).presentation p).proj z) = 0) :
    ((torus (ZMod N) d L).presentation p).proj z = 0 := by
  let X := torus (ZMod N) d L
  have he : z.val ∈ LinearMap.range (X.boundary (p+1)) :=
    (Gas.annihilator (X.d (p+1)) (X.boundary (p+1)) (X.stokes (p+1)) z.val).mp
      (vanishes z hz)
  obtain ⟨y, hy⟩ := he
  exact ((X.presentation p).proj_zero_iff z).mpr ⟨y, Subtype.ext hy⟩

theorem periods_injective (N d L : ℕ) [NeZero N] [NeZero L] (p : ℤ) :
    Function.Injective (periods (ZMod N) d L p) := by
  have sur : Function.Surjective ((torus (ZMod N) d L).presentation p).proj :=
    LinearMap.range_eq_top.mp (Presentation.B _).range_mkQ
  intro u v huv
  obtain ⟨z, hz⟩ := sur (u-v)
  apply sub_eq_zero.mp
  rw [← hz]
  apply periods_zero
  rw [hz, map_sub, huv, sub_self]

theorem realize_periods (u : homology (ZMod N) d L p) :
    realize (ZMod N) d L p (periods (ZMod N) d L p u) = u :=
  periods_injective N d L p (periods_realize _ _ _ _ _)

def coordinateEquiv (N d L : ℕ) [NeZero N] [NeZero L] (p : ℤ) :
    homology (ZMod N) d L p ≃ₗ[ZMod N] (Directions d (p+1) → ZMod N) where
  toLinearMap := periods (ZMod N) d L p
  invFun := realize (ZMod N) d L p
  left_inv := realize_periods
  right_inv := periods_realize _ _ _ _

theorem period_const (u : homology (ZMod N) d L p) (S : Directions d (p+1))
    (x : S.val → ZMod L) : period (ZMod N) S x u = periods (ZMod N) d L p u S := by
  exact (congrArg (period (ZMod N) S x) (realize_periods u)).symm.trans
    (period_realize (ZMod N) S x _)

theorem generator_translate (N : ℕ) [NeZero N] (S : Directions d (p+1))
    (x y : Vertex d L) : generator (ZMod N) S x = generator (ZMod N) S y := by
  apply periods_injective
  funext T
  exact (period_generator (ZMod N) T S (fun _ => -1) x).trans
    (period_generator (ZMod N) T S (fun _ => -1) y).symm

theorem direction_count (d n : ℕ) (p : ℤ) (hp : p = n) :
    Fintype.card (Directions d p) = d.choose n := by
  subst p
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun S : Finset (Fin d) => (S.card : ℤ) = n)) =
      Finset.univ.powersetCard n := by ext S; simp
  rw [he, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem homology_card (N d L n : ℕ) [NeZero N] [NeZero L] :
    Nat.card (homology (ZMod N) d L ((n : ℤ)-1)) = N ^ d.choose n := by
  rw [Nat.card_congr (coordinateEquiv N d L ((n : ℤ)-1)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, direction_count d n _ (by omega)]

end
end PolymerGas.Cubical
