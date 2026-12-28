import PolymerGas.Gauge.Glue
import PolymerGas.Gauge.Wilson
import PolymerGas.Cubical.Product

/-! Transport the winding projection and open chains between the actual
torus and its last coordinate viewed as a circle. -/
namespace PolymerGas.Gauge
open Spacetime Cubical
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

theorem carried_extend (z : X.Col (p+1+1)) :
    carried y z ↔ ∃ w, extend X p y w = z := by
  constructor
  · intro h
    refine ⟨fun i => z i.val, ?_⟩
    funext c
    by_cases hc : y c = true
    · exact extend_at X p y _ ⟨c,hc⟩
    · exact (extend_zero X p y _ c hc).trans (h c hc).symm
  · rintro ⟨w,rfl⟩
    exact extend_zero X p y w

theorem image_carried (v : (X.presentation (p+1)).H) :
    v ∈ image X p y ↔ ∃ z : (X.presentation (p+1)).Cycle,
      carried y z.val ∧ (X.presentation (p+1)).proj z = v := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨⟨extend X p y w.val, by
      change X.boundary (p+1) _ = 0
      rw [extend_boundary]; exact w.property⟩,extend_zero X p y w.val,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨w,hw⟩ := (carried_extend X p y _).mp hz
    have hc : openBoundary X p y w = 0 := by
      rw [← extend_boundary,hw]
      exact z.property
    refine ⟨⟨w,hc⟩,?_⟩
    exact congrArg (X.presentation (p+1)).proj (Subtype.ext hw)

variable (N d L : ℕ) [NeZero L] (q : ℤ)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "A" => torus R (d+1) L

def unstack : (A).Col (q+1) ≃ₗ[R] Col (T) q L :=
  LinearEquiv.funCongrLeft R R (stackEquiv R d L q)

theorem unstack_boundary (z : (A).Col (q+1+1)) :
    (product (T) L).boundary q (unstack N d L (q+1) z) =
      unstack N d L q ((A).boundary (q+1) z) := by
  funext i
  change (∑ j, (product (T) L).bd q i j * z (stackEquiv R d L (q+1) j)) =
    ∑ c, (A).bd (q+1) (stackEquiv R d L q i) c * z c
  apply Fintype.sum_equiv (stackEquiv R d L (q+1))
  intro j
  rw [product_entry]

def productCycle : ((A).presentation (q+1)).Cycle →ₗ[R]
    ((product (T) L).presentation q).Cycle where
  toFun z := ⟨unstack N d L (q+1) z.val, by
    change (product (T) L).boundary q _ = 0
    rw [unstack_boundary,show (A).boundary (q+1) z.val = 0 from z.property,map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem productCycle_surj : Function.Surjective (productCycle N d L q) := by
  intro z
  obtain ⟨w,hw⟩ := (unstack N d L (q+1)).surjective z.val
  have hc : (A).boundary (q+1) w = 0 := by
    apply (unstack N d L q).injective
    rw [← unstack_boundary,hw,map_zero]
    exact z.property
  exact ⟨⟨w,hc⟩,Subtype.ext hw⟩

def projection : ((A).presentation (q+1)).H →ₗ[R] ((T).presentation q).H :=
  ((A).presentation (q+1)).descend
    ((cutClass (T) q (0 : ZMod L)).comp
      (((product (T) L).presentation q).proj.comp (productCycle N d L q))) (by
        intro w
        have h : productCycle N d L q (((A).presentation (q+1)).bd w) =
            ((product (T) L).presentation q).bd (unstack N d L (q+1+1) w) :=
          Subtype.ext (unstack_boundary N d L (q+1) w).symm
        simp only [LinearMap.comp_apply,h]
        rw [(((product (T) L).presentation q).proj_zero_iff _).mpr ⟨_,rfl⟩,map_zero])

theorem projection_proj (z : ((A).presentation (q+1)).Cycle) :
    projection N d L q (((A).presentation (q+1)).proj z) =
      cutClass (T) q (0 : ZMod L) (((product (T) L).presentation q).proj
        (productCycle N d L q z)) := rfl

theorem projection_surj : Function.Surjective (projection N d L q) := by
  intro α
  obtain ⟨w,hw⟩ := (winding_bijective (T) q (0 : ZMod L)).2 (0,α)
  obtain ⟨z,rfl⟩ := ((product (T) L).presentation q).proj_surj w
  obtain ⟨u,rfl⟩ := productCycle_surj N d L q z
  exact ⟨_,(projection_proj N d L q u).trans (congrArg Prod.snd hw)⟩

end
end PolymerGas.Gauge
