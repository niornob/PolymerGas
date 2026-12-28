import PolymerGas.Thermal.LightClusters

/-! Lifts of ordered tuples are counted before dividing by the factorial.
The order and all repetitions are kept. Zero kernels determine the graph. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Cluster

variable {I J : Type} (K : I → I → ℂ) (z : I → ℂ) (a : I → ℝ)
    (H : J → J → ℂ) (v : J → ℂ) (d : J → ℝ) (b n : ℕ)

def interactions (u : Fin (n+1) → I) :=
  (edges Finset.univ).filter fun e => edgeWeight K u e ≠ 0

abbrev ShortTuple := {u : Fin (n+1) → I //
  (∑ i, a (u i)) < (b:ℝ) ∧ Spans Finset.univ (interactions K n u)}

def TwoLifts : Prop :=
  ∃ e : Bool × ShortTuple K a b n ≃ ShortTuple H d b n,
    ∀ c u, (∀ i, v ((e (c,u)).val i) = z (u.val i)) ∧
      ∀ i j, H ((e (c,u)).val i) ((e (c,u)).val j) = K (u.val i) (u.val j)

theorem disconnected_zero (u : Fin (n+1) → I)
    (hu : ¬ Spans Finset.univ (interactions K n u)) :
    connectedWeight K z u = 0 := by
  rw [connectedWeight,phi,if_pos Finset.univ_nonempty]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro g hg
  obtain ⟨hsub,hspan⟩ := mem_connected.mp hg
  by_contra hn
  apply hu
  refine spans_mono ?_ hspan
  intro e he
  exact Finset.mem_filter.mpr ⟨hsub he,fun hz => hn (Finset.prod_eq_zero he hz)⟩

theorem weight_congr (u : Fin (n+1) → I) (w : Fin (n+1) → J)
    (hz : ∀ i, v (w i) = z (u i)) (hk : ∀ i j, H (w i) (w j) = K (u i) (u j)) :
    connectedWeight H v w = connectedWeight K z u := by
  simp only [connectedWeight,phi,edgeWeight,hz,hk]

variable [Fintype I] [Fintype J]

theorem short_sum :
    lightCoeff K z a b n = ((n+1).factorial : ℂ)⁻¹ *
      ∑ u : ShortTuple K a b n, connectedWeight K z u.val := by
  unfold lightCoeff
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun u : Fin (n+1) → I => (∑ i, a (u i)) < (b:ℝ) ∧
      Spans Finset.univ (interactions K n u))) (by simp) (connectedWeight K z)]
  rw [← Finset.filter_filter]
  symm
  exact Finset.sum_subset (Finset.filter_subset _ _)
    (fun u hu hn => disconnected_zero K z n u (fun h => hn (Finset.mem_filter.mpr ⟨hu,h⟩)))

theorem lift_count (h : TwoLifts K z a H v d b n) :
    lightCoeff H v d b n = lightCoeff K z a b n + lightCoeff K z a b n := by
  obtain ⟨e,he⟩ := h
  rw [short_sum,short_sum,← mul_add]
  congr 1
  rw [← e.sum_comp (fun u => connectedWeight H v u.val),Fintype.sum_prod_type]
  have hx (c : Bool) : (∑ u : ShortTuple K a b n, connectedWeight H v (e (c,u)).val) =
      ∑ u : ShortTuple K a b n, connectedWeight K z u.val :=
    Finset.sum_congr rfl fun u _ => weight_congr K z H v n _ _ (he c u).1 (he c u).2
  simp only [hx,Fintype.sum_bool]

end
end PolymerGas.Thermal
