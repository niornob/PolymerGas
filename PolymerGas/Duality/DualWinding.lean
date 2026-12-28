import PolymerGas.Duality.ProductChains
import PolymerGas.Geometry.Kunneth

/-! The dual winding decomposition on the original labels of the gas. -/
namespace PolymerGas

noncomputable section
variable {R : Type} [CommRing R]

namespace Presentation
variable {P Q : Presentation R} (e : P.Cycle ≃ₗ[R] Q.Cycle)
    (f : P.Fill ≃ₗ[R] Q.Fill) (h : ∀ a, e (P.bd a) = Q.bd (f a))

def induced : P.H →ₗ[R] Q.H :=
  P.descend (Q.proj.comp e.toLinearMap) (by
    intro a
    change Q.proj (e (P.bd a)) = 0
    rw [h]
    exact (Q.proj_zero_iff _).mpr ⟨_,rfl⟩)

theorem induced_proj (x : P.Cycle) :
    induced e f h (P.proj x) = Q.proj (e x) := rfl

theorem induced_bijective : Function.Bijective (induced e f h) := by
  constructor
  · intro u v huv
    obtain ⟨x,rfl⟩ := P.proj_surj u
    obtain ⟨y,rfl⟩ := P.proj_surj v
    rw [induced_proj,induced_proj,Q.proj_eq] at huv
    obtain ⟨b,hb⟩ := huv
    obtain ⟨a,rfl⟩ := f.surjective b
    apply (P.proj_eq x y).mpr
    exact ⟨a,e.injective (by rw [h,map_sub,hb])⟩
  · intro v
    obtain ⟨y,rfl⟩ := Q.proj_surj v
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨P.proj x,rfl⟩

def inducedEquiv : P.H ≃ₗ[R] Q.H :=
  LinearEquiv.ofBijective (induced e f h) (induced_bijective e f h)

end Presentation

namespace Duality
open Spacetime

variable {X : Cellular R} (Y : Dual X) (d M : ℕ) [NeZero M]
    (p q : ℤ) (h : p+1+1+1+(q+1) = d)

def dualProductEquiv :
    ((productDual X M).presentation p).H ≃ₗ[R]
      ((product (physical Y d) M).presentation q).H :=
  Presentation.inducedEquiv (pushCycles Y d M p q h)
    (pushDual Y d M (p+1) (q+1+1) (by omega)) (push_filling Y d M p q h)

def dualKunneth (i : ZMod M) :
    ((productDual X M).presentation p).H ≃ₗ[R]
      ((physical Y d).presentation (q+1)).H × ((physical Y d).presentation q).H :=
  (dualProductEquiv Y d M p q h).trans (kunneth (physical Y d) q i)

theorem dualKunneth_proj (i : ZMod M) (z : ((productDual X M).presentation p).Cycle) :
    dualKunneth Y d M p q h i (((productDual X M).presentation p).proj z) =
      (((physical Y d).presentation (q+1)).proj
          (spatialCycle (physical Y d) q M (pushCycles Y d M p q h z)),
       ((physical Y d).presentation q).proj
          (cutCycle (physical Y d) q i (pushCycles Y d M p q h z))) := rfl

theorem dual_cut_independent (i j : ZMod M) (u : ((productDual X M).presentation p).H) :
    (dualKunneth Y d M p q h i u).2 = (dualKunneth Y d M p q h j u).2 :=
  LinearMap.congr_fun (cut_independent (physical Y d) q i j) (dualProductEquiv Y d M p q h u)

end Duality
end
end PolymerGas
