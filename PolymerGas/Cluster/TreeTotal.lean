import PolymerGas.Cluster.Assign

/-! Restore all nonroot weights and sum independently over the two vertex sets. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V P : Type} [LinearOrder V] [Fintype V] [Fintype P]
  (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)
  {s b : Finset V} {r p v : V} {x : P} {u : V → P}

omit [Fintype V] [Fintype P] in
theorem site_split (hb : b ⊆ s.erase r) (hv : v ∈ b) (u : V → P) :
    (∏ i ∈ s.erase r, site z a (u i)) =
      (∏ i ∈ (s \ b).erase r, site z a (u i)) *
      ((∏ i ∈ b.erase v, site z a (u i)) * site z a (u v)) := by
  have he : (s \ b).erase r = s.erase r \ b := by
    ext i
    simp [Finset.mem_erase, and_assoc]
  rw [he, Finset.prod_erase_mul _ _ hv, Finset.prod_sdiff hb]

theorem rooted_split (hs : ∀ x y, ζ x y = ζ y x) (hr : r ∈ s) (hp : p ∈ s.erase r)
    (hu : u ∈ assignments s r x) :
    rooted ζ z a s r u ≤ ∑ b ∈ (s.erase r).powerset with p ∈ b, ∑ v ∈ b,
      branch ζ z a x (u v) * (rooted ζ z a b v u * rooted ζ z a (s \ b) r u) := by
  unfold rooted
  refine (mul_le_mul_of_nonneg_right (tree_split ζ u hs hr hp)
    (Finset.prod_nonneg fun _ _ => site_nonneg _ _ _)).trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [site_split z a (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1) hv,
    assign_root hu, branch]
  unfold site
  ring

theorem total_split (hs : ∀ x y, ζ x y = ζ y x) (hr : r ∈ s) (hp : p ∈ s.erase r)
    (x : P) :
    total ζ z a s r x ≤ ∑ b ∈ (s.erase r).powerset with p ∈ b, ∑ v ∈ b,
      (∑ y, branch ζ z a x y * total ζ z a b v y) * total ζ z a (s \ b) r x := by
  refine (Finset.sum_le_sum fun u hu => rooted_split ζ z a hs hr hp (x := x) (u := u) hu).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun v _ => sum_branches ζ z a s b r v x

theorem total_single (r : V) (x : P) : total ζ z a {r} r x = 1 := by
  have he : edges {r} = ∅ := by
    ext ⟨i,j⟩
    simp [mem_edges]
    grind
  have hs : Spans {r} ∅ := by simp [Spans, Linked]
  have hf : Forest (∅ : Finset (V × V)) := by simp [Forest]
  have ht : trees {r} = {∅} := by
    simp [trees,connected,he,Finset.filter_singleton,hs,hf]
  have hu : assignments {r} r x = {fun _ => x} := by
    ext u
    simp [assignments, funext_iff]
  simp [total, hu, rooted, treeSum, ht]

theorem root_as_total (x : P) (n : ℕ) :
    rootTerm ζ z a x n = (n.factorial : ℝ)⁻¹ *
      total ζ z a (Finset.univ : Finset (Fin (n+1))) 0 x := by
  have hu : assignments Finset.univ (0 : Fin (n+1)) x =
      Finset.univ.filter (fun u : Fin (n+1) → P => u 0 = x) := by
    ext u
    simp [assignments, Finset.mem_erase]
  rw [rootTerm, total, hu]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold rooted treeSum site
  congr 1
  refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
  · intro i _
    simp
  · intro i _ j _ h
    exact Fin.succ_injective _ h
  · intro i hi
    have h := (Finset.mem_erase.mp hi).1
    exact ⟨i.pred h, Finset.mem_univ _, Fin.succ_pred i h⟩
  · intro _ _
    rfl

end
end PolymerGas.Cluster
