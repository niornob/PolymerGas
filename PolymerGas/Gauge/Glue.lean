import PolymerGas.Gauge.Cut

/-! On both closed slabs allow either filling to use the interface faces.
The first has the signed seam as boundary and the second its negative. -/
namespace PolymerGas.Gauge
open Spacetime Cubical
noncomputable section

def carried {I R : Type} [Zero R] (y : I → Bool) (z : I → R) : Prop :=
  ∀ c, y c ≠ true → z c = 0

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]
    (X : Cellular R) (p : ℤ) (m : ZMod L) (hm : m ≠ 0)
    (y : Spacetime.Cell X (p+1) L → Bool)

def leftSlab (z : Col X (p+1) L) : Prop :=
  (∀ i, m.val < i.val → hor X (p+1) z i = 0) ∧
  (∀ i, m.val ≤ i.val → vert X (p+1) z i = 0)

def rightSlab (z : Col X (p+1) L) : Prop :=
  (∀ i, i ≠ 0 → i.val < m.val → hor X (p+1) z i = 0) ∧
  (∀ i, i.val < m.val → vert X (p+1) z i = 0)

def bothSlabs (a b : X.Col (p+1)) : Prop :=
  ∃ u v : Col X (p+1) L, carried y u ∧ carried y v ∧
    leftSlab X p m u ∧ rightSlab X p m v ∧
    (product X L).boundary p u = seam X p m a b ∧
    (product X L).boundary p v = -seam X p m a b

omit [NeZero L] in
theorem split_carried (z : Col X (p+1) L) (hy : carried y z) :
    carried y (firstPiece X p m z) ∧ carried y (z - firstPiece X p m z) := by
  have he : carried y (firstPiece X p m z) := by
    rintro (⟨i,c⟩|⟨i,c⟩) h
    · change hor X (p+1) (firstPiece X p m z) i c = 0
      rw [first_hor]
      split
      · exact hy _ h
      · rfl
    · change vert X (p+1) (firstPiece X p m z) i c = 0
      rw [first_vert]
      split
      · exact hy _ h
      · rfl
  exact ⟨he, fun c h => by rw [Pi.sub_apply, hy c h, he c h, sub_zero]⟩

include hm in
theorem cut_slabs (z : Col X (p+1) L) (hz : (product X L).boundary p z = 0)
    (hy : carried y z) :
    bothSlabs X p m y (vert X (p+1) z (-1)) (vert X (p+1) z (m-1)) := by
  obtain ⟨hu,hv⟩ := split_carried X p m y z hy
  have he := cut_boundary X p m hm z hz
  refine ⟨_,_,hu,hv,⟨?_,?_⟩,⟨?_,?_⟩,he, by rw [map_sub,hz,he,zero_sub]⟩
  · intro i hi
    rw [first_hor, if_neg (not_lt.mpr hi.le)]
  · intro i hi
    rw [first_vert, if_neg (not_lt.mpr hi)]
  · intro i _ hi
    change hor X (p+1) z i - hor X (p+1) (firstPiece X p m z) i = 0
    rw [first_hor, if_pos hi, sub_self]
  · intro i hi
    change vert X (p+1) z i - vert X (p+1) (firstPiece X p m z) i = 0
    rw [first_vert, if_pos hi, sub_self]

include hm in
theorem glue_slabs (a b : (X.presentation p).Cycle) (h : bothSlabs X p m y a.val b.val) :
    ∃ z : ((product X L).presentation p).Cycle, carried y z.val ∧
      cutClass X p (0 : ZMod L) (((product X L).presentation p).proj z) =
        (X.presentation p).proj a := by
  obtain ⟨u,v,hu,hv,hl,hr,he,hf⟩ := h
  have hc : (product X L).boundary p (u+v) = 0 := by rw [map_add,he,hf,add_neg_cancel]
  let z : ((product X L).presentation p).Cycle := ⟨u+v,hc⟩
  refine ⟨z,fun c h => by change u c + v c = 0; rw [hu c h,hv c h,add_zero],?_⟩
  rw [cut_proj]
  apply ((X.presentation p).proj_eq _ _).mpr
  let e := (-1 : R)^(p+1).natAbs
  refine ⟨e • hor X (p+1) u 0,Subtype.ext ?_⟩
  change X.boundary (p+1) (e • hor X (p+1) u 0) =
    vert X (p+1) u 0 + vert X (p+1) v 0 - a.val
  have h₀ : (0 : ZMod L).val < m.val := by
    rw [ZMod.val_zero]
    exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero m).mp hm)
  have hh := boundary_hor X p u 0
  rw [he,seam_hor,if_neg (Ne.symm hm),if_pos rfl,zero_sub,zero_sub,
    hl.2 _ (last_val m),zero_sub,smul_neg,smul_neg] at hh
  have hg : X.boundary (p+1) (hor X (p+1) u 0) = e • (vert X (p+1) u 0 - a.val) := by
    rw [smul_sub,sub_eq_add_neg,add_comm (e • vert X (p+1) u 0)]
    exact (eq_sub_of_add_eq hh.symm).trans (by rw [sub_neg_eq_add])
  rw [hr.2 _ h₀,add_zero,map_smul,hg,smul_smul]
  simp [e,← mul_pow]

end
end PolymerGas.Gauge
