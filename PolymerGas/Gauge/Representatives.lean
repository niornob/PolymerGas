import PolymerGas.Gauge.Slabs
import PolymerGas.Gauge.FixedBound

/-! Embed representatives in the two slices. The collapse map recovers
their original classes. One admissible filling already forces agreement. -/
namespace PolymerGas.Gauge
open Spacetime Cubical
open scoped Classical
noncomputable section

variable {N d L : ℕ} [NeZero L] (q : ℤ) (m : ZMod L)
local notation "R" => ZMod N
local notation "T" => torus R d L
local notation "A" => torus R (d+1) L

def embedSlice (a : (T).Col (q+1)) :=
  (unstack N d L q).symm (atSlice (T) q m a)

theorem slice_closed_chain (a : (T).Col (q+1)) (h : (T).boundary q a = 0) :
    (A).boundary q (embedSlice q m a) = 0 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, q = i+1 := ⟨q-1,by omega⟩
  apply (unstack N d L i).injective
  rw [← unstack_boundary,embedSlice,LinearEquiv.apply_symm_apply,map_zero]
  apply col_ext (T) i L
  · intro j
    rw [boundary_hor,slice_hor,slice_vert,slice_vert,sub_self,smul_zero,add_zero]
    split
    · exact h
    · exact map_zero _
  · intro j
    rw [boundary_vert,slice_vert,map_zero]
    rfl

theorem slice_not_boundary (a : (T).Col (q+1)) (h : a ∉ LinearMap.range ((T).boundary (q+1))) :
    embedSlice q m a ∉ LinearMap.range ((A).boundary (q+1)) := by
  rintro ⟨w,hw⟩
  apply h
  refine ⟨collapse (T) (q+1) (unstack N d L (q+1) w),?_⟩
  rw [← collapse_boundary,unstack_boundary,hw,embedSlice,LinearEquiv.apply_symm_apply]
  simp [collapse,slice_hor]

variable (p : ℕ) (α : ((torus (ZMod N) d L).presentation p).H)
    (hm : m ≠ 0) (ha : α ≠ 0)

include ha in
theorem representative_winds (a : Rep p α) : winds p (embedSlice p m a.val.val) := by
  refine ⟨slice_closed_chain _ _ _ a.val.property,slice_not_boundary _ _ _ ?_⟩
  rintro ⟨w,hw⟩
  exact ha (a.property.symm.trans ((((T).presentation p).proj_zero_iff a.val).mpr
    ⟨w,Subtype.ext hw⟩))

include hm in
theorem slices_disjoint (a b : (T).Col (p+1)) :
    Disjoint (sitesOf p (embedSlice p (0 : ZMod L) a)) (sitesOf p (embedSlice p m b)) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd'
  obtain ⟨j,rfl⟩ := (stackEquiv R d L p).surjective c
  have he (i : ZMod L) (w : (T).Col (p+1)) :
      embedSlice p i w (stackEquiv R d L p j) = atSlice (T) p i w j :=
    congrFun ((unstack N d L p).apply_symm_apply (atSlice (T) p i w)) j
  have h₁ := (Finset.mem_filter.mp hc).2
  have h₂ := (Finset.mem_filter.mp hd').2
  rw [he] at h₁ h₂
  rcases j with ⟨i,x⟩ | ⟨i,x⟩
  · change hor (T) p (atSlice (T) p (0 : ZMod L) a) i x ≠ 0 at h₁
    change hor (T) p (atSlice (T) p m b) i x ≠ 0 at h₂
    by_cases h : i = m
    · exact h₁ (by rw [slice_hor,if_neg (h ▸ hm)]; rfl)
    · exact h₂ (by rw [slice_hor,if_neg h]; rfl)
  · exact h₁ rfl

def difference (r : PairOf p α) :=
  embedSlice p (0 : ZMod L) r.1.val.val - embedSlice p m r.2.val.val

theorem slab_fills (y : OpenSet (A) p) (r : PairOf p α) (h : admissible p m α y r) :
    fills (A) p (difference m p α r) y := by
  obtain ⟨u,v,hu,_,_,_,he,_⟩ := h
  let z := (unstack N d L (p+1)).symm u
  have hz : unstack N d L (p+1) z = u := LinearEquiv.apply_symm_apply _ _
  have hc : carried y z := (unstack_carried p y z).mp (hz.symm ▸ hu)
  obtain ⟨w,hw⟩ := (carried_extend (A) p y z).mp hc
  let e := (-1 : R)^((p : ℤ)+1).natAbs
  refine ⟨-(e • w),?_⟩
  rw [map_neg,map_smul,← extend_boundary,hw]
  apply (unstack N d L p).injective
  rw [map_neg,map_smul,← unstack_boundary,hz,he,difference,map_sub,embedSlice,embedSlice,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,seam,smul_smul]
  simp [e,← mul_pow]

end
end PolymerGas.Gauge
