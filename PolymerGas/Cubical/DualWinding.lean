import PolymerGas.Cubical.Intersection
import PolymerGas.Cubical.Decompose
import PolymerGas.Cubical.FiberBound

/-! Magnetic winding uses the complementary dimension. The proof uses
the cochain normal form directly and works over a commutative ring. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {d L : ℕ} [NeZero L] {R : Type} [CommRing R] {p : ℤ}

theorem sheet_coefficients (w : (torus R d L).Col (p+1))
    (hw : (torus R d L).d (p+1) w = 0) :
    ∃ (g : Cell d L p → R) (k : Directions d (p+1) → R),
      (∀ (T : Directions d (p+1)) (y : Vertex d L), w ⬝ᵥ sheet R T y = k T) ∧
      (k = 0 → w = (torus R d L).d p g) := by
  obtain ⟨g,k,he⟩ := cocycle_expansion w hw
  refine ⟨g,k,?_,fun hk => by rw [he, hk]; simp⟩
  intro T y
  rw [he, add_dotProduct, Cellular.stokes, sheet_cycle, dotProduct_zero, zero_add,
    sum_dotProduct]
  simp_rw [smul_dotProduct]
  have h (S : Directions d (p+1)) :
      (fun c : (torus R d L).cell (p+1) => probe R S.val (fun _ => -1) c.val) ⬝ᵥ sheet R T y =
      if T = S then 1 else 0 := probe_sheet R S T _ y
  simp [h]

theorem dual_detection (z : ((dual R d L).presentation p).Cycle)
    (hz : ((dual R d L).presentation p).proj z ≠ 0) :
    ∃ S : Directions d (p+1+1), ∀ y : Vertex d L,
      (dual R d L).intersection (p+1+1) z.val (sheet R S y) ≠ 0 := by
  let Y := dual R d L
  let w := Y.vartheta (p+1+1) z.val
  have hw : (torus R d L).d (p+1+1) w = 0 := by
    unfold w
    rw [Dual.map_boundary, show Y.boundary (p+1+1) z.val = 0 from z.property, map_zero]
  obtain ⟨g,k,hk,hg⟩ := sheet_coefficients w hw
  have hn : k ≠ 0 := by
    intro he
    apply hz
    apply ((Y.presentation p).proj_zero_iff z).mpr
    refine ⟨(Y.vartheta (p+1)).symm g, Subtype.ext ?_⟩
    change Y.boundary (p+1) ((Y.vartheta (p+1)).symm g) = z.val
    apply (Y.vartheta (p+1+1)).injective
    rw [← Dual.map_boundary, LinearEquiv.apply_symm_apply]
    exact (hg he).symm
  obtain ⟨S,hS⟩ := Function.ne_iff.mp hn
  exact ⟨S, fun y => (hk S y).trans_ne hS⟩

theorem dual_winding_support [DecidableEq R] (z : ((dual R d L).presentation p).Cycle)
    (hz : ((dual R d L).presentation p).proj z ≠ 0) :
    L ^ (d - (p+1+1)).toNat ≤
      (Finset.univ.filter (fun c : (dual R d L).cell (p+1+1) => z.val c ≠ 0)).card := by
  obtain ⟨S, hS⟩ := dual_detection z hz
  let U := S.valᶜ
  let Y := dual R d L
  let proj (a : Y.cell (p+1+1)) := restrict U (Y.θ (p+1+1) a).val.1
  have he (x : U → ZMod L) : ∃ a : Y.cell (p+1+1), z.val a ≠ 0 ∧ proj a = x := by
    let y := embed U (0 : Vertex d L) x
    have hn := hS y
    change ¬((Y.vartheta (p+1+1) z.val : Cell d L (p+1+1) → R) ⬝ᵥ sheet R S y = 0) at hn
    erw [sheet_sum] at hn
    by_contra h
    apply hn
    apply Finset.sum_eq_zero
    intro t _
    by_contra ht
    apply h
    refine ⟨(Y.θ (p+1+1)).symm (tile S y t), ht, ?_⟩
    unfold proj
    rw [Equiv.apply_symm_apply]
    have hxy : restrict U y = x := restrict_embed U 0 x
    refine Eq.trans ?_ hxy
    funext j
    have hj : j.val ∉ S.val := Finset.mem_compl.mp j.property
    simp [restrict, tile, embed, hj]
  have hb := fiber_bound z.val proj he
  have hc : U.card = (d - (p+1+1)).toNat := by
    have h := compl_degree S.val
    rw [S.property] at h
    simpa [U] using congrArg Int.toNat h
  rw [Fintype.card_fun, Fintype.card_coe, ZMod.card, hc] at hb
  exact hb

end
end PolymerGas.Cubical
