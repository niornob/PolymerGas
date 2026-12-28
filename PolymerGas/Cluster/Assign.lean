import PolymerGas.Cluster.TreeSplit

/-! Extend a labelling by the root value outside the vertex set. This permits
recursion inside the original ordered type, without permuting vertices. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V P : Type} [LinearOrder V] [Fintype V] [Fintype P]
  (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

def assignments (s : Finset V) (r : V) (x : P) :=
  Finset.univ.filter fun u : V → P => ∀ i, i ∉ s.erase r → u i = x

def site (x : P) := ‖z x‖ * Real.exp (a x)

def rooted (s : Finset V) (r : V) (u : V → P) :=
  treeSum ζ u s * ∏ i ∈ s.erase r, site z a (u i)

def total (s : Finset V) (r : V) (x : P) :=
  ∑ u ∈ assignments s r x, rooted ζ z a s r u

variable {s b : Finset V} {r v : V} {x y : P} {u w : V → P}

theorem assign_root (hu : u ∈ assignments s r x) : u r = x :=
  (Finset.mem_filter.mp hu).2 r (Finset.notMem_erase _ _)

omit [Fintype P] in
theorem site_nonneg (x : P) : 0 ≤ site z a x := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

omit [Fintype V] [Fintype P] in
theorem rooted_nonneg (s : Finset V) (r : V) (u : V → P) : 0 ≤ rooted ζ z a s r u :=
  mul_nonneg (tree_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => site_nonneg _ _ _)

theorem total_nonneg (s : Finset V) (r : V) (x : P) : 0 ≤ total ζ z a s r x :=
  Finset.sum_nonneg fun _ _ => rooted_nonneg _ _ _ _ _ _

omit [Fintype V] [Fintype P] in
theorem rooted_congr (hu : ∀ i ∈ s, u i = w i) :
    rooted ζ z a s r u = rooted ζ z a s r w := by
  unfold rooted treeSum
  congr 1
  · refine Finset.sum_congr rfl fun t ht => Finset.prod_congr rfl fun e he => ?_
    obtain ⟨hi,hj,_⟩ := mem_edges.mp ((mem_trees.mp ht).1 he)
    rw [edgeWeight, edgeWeight, hu _ hi, hu _ hj]
  · exact Finset.prod_congr rfl fun i hi => by rw [hu i (Finset.mem_of_mem_erase hi)]

def glue (b : Finset V) (p : (V → P) × (V → P)) (i : V) :=
  if i ∈ b then p.1 i else p.2 i

private theorem cover_assign (s b : Finset V) (r : V) :
    ∀ u ∈ (assignments s r x).filter (fun u => u v = y),
      ∃ q ∈ assignments b v y ×ˢ assignments (s \ b) r x, u = glue b q := by
  intro u hu
  obtain ⟨hu,hy⟩ := Finset.mem_filter.mp hu
  let l := fun i => if i ∈ b then u i else y
  let d := fun i => if i ∈ b then x else u i
  have hl : l ∈ assignments b v y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    simp only [Finset.mem_erase, not_and] at hi
    unfold l
    split
    · next h => rw [of_not_not (fun hn => hi hn h),hy]
    · rfl
  have hd : d ∈ assignments (s \ b) r x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    unfold d
    split
    · rfl
    · next h =>
      apply (Finset.mem_filter.mp hu).2 i
      intro hm
      obtain ⟨hne,his⟩ := Finset.mem_erase.mp hm
      exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨his,h⟩⟩)
  refine ⟨(l,d),Finset.mem_product.mpr ⟨hl,hd⟩,?_⟩
  funext i
  by_cases h : i ∈ b <;> simp [glue,l,d,h]

theorem sum_branches (s b : Finset V) (r v : V) (x : P) :
    (∑ u ∈ assignments s r x, branch ζ z a x (u v) *
      (rooted ζ z a b v u * rooted ζ z a (s \ b) r u)) ≤
      (∑ y, branch ζ z a x y * total ζ z a b v y) * total ζ z a (s \ b) r x := by
  have maps : ∀ u ∈ assignments s r x, u v ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  let f := fun u => rooted ζ z a b v u * rooted ζ z a (s \ b) r u
  have bound := cover_sum _ _ (glue b) f
    (fun _ => mul_nonneg (rooted_nonneg _ _ _ _ _ _) (rooted_nonneg _ _ _ _ _ _))
    (cover_assign (x := x) (v := v) (y := y) s b r)
  calc
    _ = branch ζ z a x y * ∑ u ∈ (assignments s r x).filter (fun u => u v = y), f u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (branch_nonneg _ _ _ _ _)
      refine bound.trans_eq ?_
      rw [Finset.sum_product, total, total, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold f
      congr 1
      · exact rooted_congr _ _ _ fun i hi => by simp [glue,hi]
      · exact rooted_congr _ _ _ fun i hi => by simp [glue,(Finset.mem_sdiff.mp hi).2]

end
end PolymerGas.Cluster
