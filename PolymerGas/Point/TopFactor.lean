import PolymerGas.Point.SmallExpansion

namespace PolymerGas.Point
open Cluster

theorem top_factor {P V : Type} [LinearOrder V] (ζ : P → P → ℂ) (u : V → P)
    (s : Finset V) (x : V) (hx : ∀ i ∈ s, i < x) :
    factor ζ u (insert x s) = factor ζ u s * ∏ i ∈ s, (1 + ζ (u i) (u x)) := by
  have hxs : x ∉ s := by
    intro h
    exact (lt_irrefl x) (hx x h)
  have hxl : ∀ i ∈ s, ¬ x < i := by
    intro i hi h
    exact (not_lt_of_ge (le_of_lt (hx i hi))) h
  rw [factor_pairs, factor_pairs]
  have ht : (insert x s).filter (fun j => x < j) = ∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.notMem_empty,iff_false]
    rintro ⟨rfl | hi,hlt⟩
    · exact lt_irrefl _ hlt
    · exact hxl i hi hlt
  rw [Finset.prod_insert hxs,ht,Finset.prod_empty,one_mul,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [Finset.prod_filter,Finset.prod_insert hxs,if_pos (hx i hi)]
  exact mul_comm _ _

end PolymerGas.Point
