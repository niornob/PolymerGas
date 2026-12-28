import PolymerGas.Geometry.Projection
import PolymerGas.Geometry.Sweep

/-! The two winding classes of eq:kunneth. The product at index p+1
has physical degree p+2. No field or division by the time period is used. -/
namespace PolymerGas.Spacetime
open Cubical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) {M : ℕ} [NeZero M]

theorem cut_independent (i j : ZMod M) : cutClass X p i = cutClass X p j := by
  apply LinearMap.ext
  intro u
  obtain ⟨z,rfl⟩ := ((product X M).presentation p).proj_surj u
  rw [cut_proj,cut_proj]
  apply ((X.presentation p).proj_eq _ _).mpr
  refine ⟨swept X p z.val i - swept X p z.val j,Subtype.ext ?_⟩
  change X.boundary (p+1) _ = vert X (p+1) z.val i - vert X (p+1) z.val j
  rw [map_sub,swept_boundary X p z.val z.property,swept_boundary X p z.val z.property]
  abel

def joinCycle (M : ℕ) [NeZero M] (h : (X.presentation (p+1)).Cycle)
    (v : (X.presentation p).Cycle) : ((product X M).presentation p).Cycle :=
  ⟨joinChain X (p+1) M h.val v.val, by
    change (product X M).boundary p _ = 0
    rw [join_boundary,show X.boundary (p+1) h.val = 0 from h.property,
      show X.boundary p v.val = 0 from v.property, join_zero]⟩

theorem winding_representative (z : ((product X M).presentation p).Cycle) :
    ((product X M).presentation p).proj z =
      ((product X M).presentation p).proj
        (joinCycle X p M (spatialCycle X p M z) (cutCycle X p (-1) z)) := by
  apply (((product X M).presentation p).proj_eq _ _).mpr
  exact ⟨sweep X p z.val, Subtype.ext (sweep_boundary X p z.val z.property)⟩

def windingMap (i : ZMod M) :
    ((product X M).presentation p).H →ₗ[R] (X.presentation (p+1)).H × (X.presentation p).H :=
  (spatialClass X p M).prod (cutClass X p i)

theorem winding_join (i : ZMod M) (h : (X.presentation (p+1)).Cycle)
    (v : (X.presentation p).Cycle) :
    windingMap X p i (((product X M).presentation p).proj (joinCycle X p M h v)) =
      ((X.presentation (p+1)).proj h, (X.presentation p).proj v) := by
  apply Prod.ext
  · exact congrArg (X.presentation (p+1)).proj
      (show spatialCycle X p M (joinCycle X p M h v) = h from
        Subtype.ext (join_collapse X (p+1) M h.val v.val))
  · rfl

theorem winding_zero (i : ZMod M) (u : ((product X M).presentation p).H)
    (hu : windingMap X p i u = 0) : u = 0 := by
  obtain ⟨z,rfl⟩ := ((product X M).presentation p).proj_surj u
  have hh : spatialClass X p M (((product X M).presentation p).proj z) = 0 :=
    congrArg Prod.fst hu
  have hv : cutClass X p i (((product X M).presentation p).proj z) = 0 :=
    congrArg Prod.snd hu
  rw [spatial_proj] at hh
  rw [cut_independent X p i (-1), cut_proj] at hv
  obtain ⟨a,ha⟩ := ((X.presentation (p+1)).proj_zero_iff _).mp hh
  obtain ⟨b,hb⟩ := ((X.presentation p).proj_zero_iff _).mp hv
  rw [winding_representative,← ha,← hb]
  apply (((product X M).presentation p).proj_zero_iff _).mpr
  exact ⟨joinChain X (p+1+1) M a b, Subtype.ext (join_boundary X (p+1) M a b)⟩

theorem winding_bijective (i : ZMod M) : Function.Bijective (windingMap X p i) := by
  constructor
  · intro u v huv
    exact sub_eq_zero.mp (winding_zero X p i (u-v) (by rw [map_sub,huv,sub_self]))
  · rintro ⟨x,y⟩
    obtain ⟨h,rfl⟩ := (X.presentation (p+1)).proj_surj x
    obtain ⟨v,rfl⟩ := (X.presentation p).proj_surj y
    exact ⟨_,winding_join X p i h v⟩

def kunneth (i : ZMod M) :
    ((product X M).presentation p).H ≃ₗ[R] (X.presentation (p+1)).H × (X.presentation p).H :=
  LinearEquiv.ofBijective (windingMap X p i) (winding_bijective X p i)

theorem kunneth_proj (i : ZMod M) (z : ((product X M).presentation p).Cycle) :
    kunneth X p i (((product X M).presentation p).proj z) =
      ((X.presentation (p+1)).proj (spatialCycle X p M z),
        (X.presentation p).proj (cutCycle X p i z)) := rfl

end
end PolymerGas.Spacetime
