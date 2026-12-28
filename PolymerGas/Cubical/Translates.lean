import PolymerGas.Cubical.DualWinding
import PolymerGas.Cubical.Homology

/-! Parallel translates differ by boundaries. No locality of the filling
is asserted here. Both kinds of coordinate representatives attain the
winding support bound. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {d L : ℕ} [NeZero L] {p : ℤ}

theorem sheet_filling (N : ℕ) [NeZero N] (S : Directions d (p+1)) (x y : Vertex d L) :
    ∃ b, (torus (ZMod N) d L).boundary (p+1) b = sheet (ZMod N) S x - sheet (ZMod N) S y := by
  let P := (torus (ZMod N) d L).presentation p
  let c (v : Vertex d L) : P.Cycle := ⟨sheet (ZMod N) S v, sheet_cycle (ZMod N) S v⟩
  have he : P.proj (c x - c y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (generator_translate N S x y)
  obtain ⟨b,hb⟩ := (P.proj_zero_iff _).mp he
  exact ⟨b, congrArg Subtype.val hb⟩

variable (R : Type) [CommRing R]

theorem dualSheet_filling (S : Directions d (p+1)) (x y : S.val → ZMod L) :
    ∃ b, (dual R d L).boundary p b = dualSheet R S x - dualSheet R S y := by
  let Y := dual R d L
  let z := dualSheet R S x - dualSheet R S y
  have hc : Y.boundary (p+1) z = 0 := by
    unfold Y z
    rw [map_sub, dualSheet_cycle, dualSheet_cycle, sub_zero]
  have hw : (torus R d L).d (p+1) (Y.vartheta (p+1) z) = 0 := by
    rw [Dual.map_boundary, hc, map_zero]
  obtain ⟨g,k,hk,hg⟩ := sheet_coefficients _ hw
  have he : k = 0 := by
    funext T
    rw [← hk T 0]
    unfold z
    rw [map_sub, sub_dotProduct]
    change (dual R d L).intersection (p+1) (dualSheet R S x) (sheet R T 0) -
      (dual R d L).intersection (p+1) (dualSheet R S y) (sheet R T 0) = 0
    rw [dual_intersection, dual_intersection, sub_self]
  refine ⟨(Y.vartheta p).symm g, ?_⟩
  apply (Y.vartheta (p+1)).injective
  change Y.vartheta (p+1) (Y.boundary p ((Y.vartheta p).symm g)) = Y.vartheta (p+1) z
  rw [← Dual.map_boundary, LinearEquiv.apply_symm_apply, hg he]

variable [Nontrivial R]

theorem generator_ne (S : Directions d (p+1)) (y : Vertex d L) :
    generator R S y ≠ 0 := by
  intro he
  have h := period_generator R S S (fun _ => 0) y
  rw [he, map_zero, if_pos rfl] at h
  exact zero_ne_one h

theorem dualSheet_not_boundary (S : Directions d (p+1)) (x : S.val → ZMod L) :
    dualSheet R S x ∉ LinearMap.range ((dual R d L).boundary p) := by
  rintro ⟨b,hb⟩
  have h := dual_intersection R S S x 0
  rw [← hb, Dual.intersection_stokes, sheet_cycle, Dual.intersection, dotProduct_zero,
    if_pos rfl] at h
  exact zero_ne_one h

theorem dualSheet_card [DecidableEq R] (S : Directions d p) (x : S.val → ZMod L) :
    (Finset.univ.filter (fun a => dualSheet R S x a ≠ 0)).card = L ^ (d-p).toNat := by
  let T : Directions d (d-p) := ⟨S.valᶜ, (compl_degree S.val).trans (by rw [S.property])⟩
  let y := embed S.val (0 : Vertex d L) x
  have he (a : Cell d L (d-p)) : dualSheet R S x a ≠ 0 ↔ sheet R T y a ≠ 0 := by
    rw [dualSheet_at, sheet_mem]
    constructor
    · intro hn
      have ha : a.val.2 = S.valᶜ ∧ restrict S.val a.val.1 = x := by
        by_contra h
        exact hn (if_neg h)
      refine ⟨restrict T.val a.val.1, Subtype.ext (Prod.ext ?_ ha.1)⟩
      funext i
      by_cases hi : i ∈ S.val
      · have hx : a.val.1 i = x ⟨i,hi⟩ := congrFun ha.2 ⟨i,hi⟩
        simp [tile, T, embed, y, hi, hx]
      · simp [tile, T, embed, restrict, hi]
    · rintro ⟨t, rfl⟩
      have hx : restrict S.val (tile T y t).val.1 = x := by
        funext i
        simp [tile, T, y, embed, restrict, i.property]
      rw [if_pos ⟨rfl,hx⟩]
      exact one_ne_zero
  have h : Finset.univ.filter (fun a => dualSheet R S x a ≠ 0) =
      Finset.univ.filter (fun a => sheet R T y a ≠ 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact he a
  rw [h, sheet_card]

end
end PolymerGas.Cubical
