import PolymerGas.Cluster.Detach
import PolymerGas.Cluster.Roots

/-! A nonnegative covering sum suffices for the bound. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

theorem cover_sum {I J : Type} (s : Finset I) (t : Finset J) (f : J → I)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ i ∈ s, ∃ j ∈ t, i = f j) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ t, w (f j) := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t with f j = i, w (f j) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨j,hj,rfl⟩ := hs i hi
      exact Finset.single_le_sum (f := fun j => w (f j)) (fun _ _ => hw _)
        (Finset.mem_filter.mpr ⟨hj,rfl⟩)
    _ ≤ _ := by
      rw [Finset.sum_fiberwise_eq_sum_filter t s f (fun j => w (f j))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hw _)

variable {V P : Type} [LinearOrder V] {s : Finset V} {r p : V}
  (ζ : P → P → ℂ) (u : V → P)

def treeSum (s : Finset V) := ∑ t ∈ trees s, ∏ e ∈ t, ‖edgeWeight ζ u e‖

theorem tree_nonneg (s : Finset V) : 0 ≤ treeSum ζ u s :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem tree_split (hs : ∀ x y, ζ x y = ζ y x) (hr : r ∈ s) (hp : p ∈ s.erase r) :
    treeSum ζ u s ≤ ∑ a ∈ (s.erase r).powerset with p ∈ a, ∑ v ∈ a,
      ‖ζ (u r) (u v)‖ * (treeSum ζ u a * treeSum ζ u (s \ a)) := by
  let choices := ((s.erase r).powerset.filter (fun a => p ∈ a)).sigma fun a =>
    a ×ˢ (trees a ×ˢ trees (s \ a))
  let join := fun q : Σ _ : Finset V, V × Finset (V × V) × Finset (V × V) =>
    insert (arc r q.2.1) (q.2.2.1 ∪ q.2.2.2)
  have hc : ∀ t ∈ trees s, ∃ j ∈ choices, t = join j := by
    intro t ht
    obtain ⟨a,ha,hpa,v,hv,g,hg,h,hh,eq⟩ := detach ht hr hp
    exact ⟨⟨a,v,g,h⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨ha,hpa⟩,
      Finset.mem_product.mpr ⟨hv, Finset.mem_product.mpr ⟨hg,hh⟩⟩⟩,eq⟩
  refine (cover_sum _ _ join (fun t => ∏ e ∈ t, ‖edgeWeight ζ u e‖)
    (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) hc).trans_eq ?_
  unfold choices
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hn : r ∉ a := fun h => Finset.notMem_erase _ _
    (Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1 h)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_product, treeSum, treeSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hga := (mem_trees.mp hg).1
  have hhb := (mem_trees.mp hh).1
  have hout := arc_out (s := s) hn hv
  have hnot : arc r v ∉ g ∪ h := fun hm =>
    (Finset.mem_union.mp hm).elim (fun h => hout.1 (hga h)) (fun h => hout.2 (hhb h))
  have eq : edgeWeight ζ u (arc r v) = ζ (u r) (u v) := by
    unfold arc
    split
    · rfl
    · exact hs _ _
  dsimp only [join]
  rw [Finset.prod_insert hnot, Finset.prod_union ((disjoint_side hhb).mono_left hga), eq]

end
end PolymerGas.Cluster
