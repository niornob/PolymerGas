import PolymerGas.Gauge.Slabs
import PolymerGas.Gauge.Limits
import PolymerGas.Cubical.Evaluation
import PolymerGas.Geometry.Lifts

/-! A unit circle cochain supported on edge zero realizes the product
twist. Its evaluation factors through the winding projection. -/
namespace PolymerGas.Gauge
open Spacetime Cubical Matrix
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero L] (p : ℕ) (m : ZMod L) (hm : m ≠ 0)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "A" => torus R (d+1) L

theorem unstack_d (q : ℤ) (z : (A).Col (q+1)) :
    (product (T) L).d q (unstack N d L q z) =
      unstack N d L (q+1) ((A).d (q+1) z) := by
  funext j
  change (∑ i, (product (T) L).bd q i j * z (stackEquiv R d L q i)) =
    ∑ c, (A).bd (q+1) c (stackEquiv R d L (q+1) j) * z c
  apply Fintype.sum_equiv (stackEquiv R d L q)
  intro i
  rw [product_entry]

variable (η : (torus (ZMod N) d L).Col (p+1))
    (hη : (torus (ZMod N) d L).d (p+1) η = 0)

def productFlux := (unstack N d L (p+1)).symm (magnetic (T) p L η 0)

include hη in
theorem flux_closed : (A).d (p+1+1) (productFlux p η) = 0 := by
  apply (unstack N d L (p+1+1)).injective
  rw [← unstack_d,productFlux,LinearEquiv.apply_symm_apply,product_d,map_zero]
  exact magnetic_closed _ _ _ _ _ hη (map_zero _)

theorem flux_pair (z : (A).Col (p+1+1)) :
    z ⬝ᵥ productFlux p η = η ⬝ᵥ vert (T) (p+1) (unstack N d L (p+1) z) 0 := by
  have he (b : (A).Col (p+1+1)) :
      z ⬝ᵥ b = unstack N d L (p+1) z ⬝ᵥ unstack N d L (p+1) b :=
    (Fintype.sum_equiv (stackEquiv R d L (p+1)) _ _ (fun _ => rfl)).symm
  rw [he,productFlux,LinearEquiv.apply_symm_apply,dotProduct_comm η]
  generalize unstack N d L (p+1) z = w
  unfold dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑ i, ∑ b, w (.inl (i,b)) * (0 : R)) +
    (∑ i, ∑ b, w (.inr (i,b)) * atCut L η i b) = _
  simp only [mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single 0]
  · simp [atCut,vert]
  · intro i _ hi
    simp [atCut,hi]
  · simp

theorem flux_class :
    pairing (A) p (productFlux p η) (flux_closed p η hη) =
      (evaluate (T) p η hη).comp (projection N d L p) := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := ((A).presentation (p+1)).proj_surj v
  rw [pairing_proj,flux_pair,LinearMap.comp_apply,projection_proj,cut_proj,evaluate_proj]
  rfl

variable [NeZero N] (ξ : (torus (ZMod N) (d+1) L).Col (p+1+1))
    (hc : (torus (ZMod N) (d+1) L).d (p+1+1) ξ = 0)
    (f : ((torus (ZMod N) d L).presentation p).H →ₗ[ZMod N] ZMod N)
    (hf : pairing (torus (ZMod N) (d+1) L) p ξ hc = f.comp (projection N d L p))

include hm hf in
theorem detected (y : OpenSet (A) p) :
    ¬ solvable (A) p ξ y ↔ ∃ α, f α ≠ 0 ∧ slabEvent p m α y := by
  rw [restriction_iff _ _ _ _ hc,hf]
  constructor
  · intro h
    obtain ⟨v,hv,hn⟩ := Set.not_subset.mp h
    exact ⟨_,hn,(slab_iff p m hm _ y).mpr ⟨v,hv,rfl⟩⟩
  · rintro ⟨α,hn,h⟩ he
    obtain ⟨v,hv,rfl⟩ := (slab_iff p m hm _ y).mp h
    exact hn (he hv)

include hm hf in
theorem two_slab_twist (β k : ℝ) (hβ : 0 < β) :
    1 - Real.exp (-β * cost (A) p β k ξ) =
      event (openLaw (β*k) (A) p) (fun y => ∃ α, f α ≠ 0 ∧ slabEvent p m α y) := by
  have he : Real.exp (-β * cost (A) p β k ξ) =
      event (openLaw (β*k) (A) p) (solvable (A) p ξ) := by
    rw [exp_cost _ _ _ _ _ hβ,ratio,twist_probability]
    rfl
  rw [he,← event_compl (open_total _ _ _)]
  exact congrArg (event _) (funext fun y => propext (detected p m hm ξ hc f hf y))

end
end PolymerGas.Gauge
