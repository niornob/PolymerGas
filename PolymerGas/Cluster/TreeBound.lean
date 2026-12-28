import PolymerGas.Cluster.Kruskal
import PolymerGas.Cluster.Interval

/-! Sum over the optional edges before applying the triangle inequality. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V P : Type} [LinearOrder V]

theorem tree_sum (k : V × V → ℕ) (hk : Function.Injective k)
    (ζ : P → P → ℂ) (u : V → P) {s : Finset V} (hs : s.Nonempty) :
    phi ζ u s = ∑ t ∈ trees s, (∏ e ∈ t, edgeWeight ζ u e) *
      ∏ e ∈ optional k s t, (1 + edgeWeight ζ u e) := by
  have maps : ∀ g ∈ connected s, keep k g ∈ trees s := fun _ hg => keep_tree k hk hg
  rw [phi, if_pos hs, ← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [keep_fiber k ht]
  exact interval_sum _ _ _ (optional_disjoint k s t)

/-- The tree estimate holds with repeated polymer labels and arbitrary complex weights. -/
theorem cluster_tree [Fintype V] (ζ : P → P → ℂ) (hb : ∀ a b, ‖1 + ζ a b‖ ≤ 1)
    (u : V → P) {s : Finset V} (hs : s.Nonempty) :
    ‖phi ζ u s‖ ≤ ∑ t ∈ trees s, ∏ e ∈ t, ‖edgeWeight ζ u e‖ := by
  let k := fun e => (Fintype.equivFin (V × V) e).val
  have hk : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin _).injective
  rw [tree_sum k hk ζ u hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [norm_mul, norm_prod, norm_prod]
  apply mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun e _ => hb (u e.1) (u e.2))

end
end PolymerGas.Cluster
