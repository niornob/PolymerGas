import PolymerGas.Cubical.Dual
import PolymerGas.Cubical.Coordinates

/-! A coordinate probe is precisely the complementary dual sheet. Its
unique crossing with every parallel primal sheet has positive sign. -/

namespace PolymerGas.Cubical
open Matrix
open scoped Classical
noncomputable section

variable {d L : ℕ} [NeZero L] {p : ℤ} (R : Type) [CommRing R]

def dualSheet (S : Directions d p) (x : S.val → ZMod L) : (dual R d L).Col p :=
  ((dual R d L).vartheta p).symm (fun c => probe R S.val x c.val)

theorem dualSheet_at (S : Directions d p) (x : S.val → ZMod L) (c : Cell d L (d-p)) :
    dualSheet R S x c =
      if c.val.2 = S.valᶜ ∧ restrict S.val c.val.1 = x then 1 else 0 := by
  change probe R S.val x (inversePartner c.val) = _
  have he : c.val.2ᶜ = S.val ↔ c.val.2 = S.valᶜ := by
    constructor <;> intro h
    · rw [← h, compl_compl]
    · rw [h, compl_compl]
  by_cases h : c.val.2 = S.valᶜ
  · have hr : restrict S.val (inversePartner c.val).1 = restrict S.val c.val.1 := by
      funext i
      simp [restrict, inversePartner, h, i.property]
    simp only [probe, hr, show (inversePartner c.val).2 = c.val.2ᶜ from rfl, he]
  · have hn : (inversePartner c.val).2 ≠ S.val := mt he.mp h
    simp [probe, hn, h]

theorem dualSheet_cycle (S : Directions d p) (x : S.val → ZMod L) :
    (dual R d L).boundary p (dualSheet R S x) = 0 := by
  apply ((dual R d L).vartheta (p+1)).injective
  rw [← Dual.map_boundary, dualSheet, LinearEquiv.apply_symm_apply, map_zero]
  funext c
  rw [torus_d]
  exact probe_closed R S.val x c.val

theorem dual_intersection (S T : Directions d p) (x : S.val → ZMod L) (y : Vertex d L) :
    (dual R d L).intersection p (dualSheet R S x) (sheet R T y) = if T = S then 1 else 0 := by
  rw [Dual.intersection, dualSheet, LinearEquiv.apply_symm_apply]
  exact probe_sheet R S T x y

theorem sheet_tile (S : Directions d p) (y : Vertex d L) (x : S.val → ZMod L) :
    sheet R S y (tile S y x) = 1 := by
  simp [sheet, (tile_injective S y).eq_iff]

variable [Nontrivial R]

theorem sheet_mem (S : Directions d p) (y : Vertex d L) (a : Cell d L p) :
    sheet R S y a ≠ 0 ↔ ∃ x, a = tile S y x := by
  constructor
  · intro hn
    by_contra he
    exact hn (Finset.sum_eq_zero fun x _ => if_neg (fun h => he ⟨x,h⟩))
  · rintro ⟨x, rfl⟩
    rw [sheet_tile]
    exact one_ne_zero

theorem sheet_card [DecidableEq R] (S : Directions d p) (y : Vertex d L) :
    (Finset.univ.filter (fun a => sheet R S y a ≠ 0)).card = L ^ p.toNat := by
  have he : Finset.univ.filter (fun a => sheet R S y a ≠ 0) =
      Finset.univ.image (tile S y) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sheet_mem, Finset.mem_image]
    simp [eq_comm]
  have hc : S.val.card = p.toNat := by simpa using congrArg Int.toNat S.property
  rw [he, Finset.card_image_of_injective _ (tile_injective S y), Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, ZMod.card, hc]

theorem unique_crossing (S : Directions d p) (x : S.val → ZMod L) (y : Vertex d L) :
    ∃! a : Cell d L p, sheet R S y a ≠ 0 ∧
      dualSheet R S x (pairing d L p a) ≠ 0 := by
  have ht (t : S.val → ZMod L) :
      dualSheet R S x (pairing d L p (tile S y t)) = if t = x then 1 else 0 := by
    change probe R S.val x (inversePartner (partner (tile S y t).val)) = _
    rw [inverse_partner]
    simp [probe, tile, restrict_embed]
  refine ⟨tile S y x, by simp [sheet_tile, ht], ?_⟩
  rintro a ⟨ha, hb⟩
  obtain ⟨t, rfl⟩ := (sheet_mem R S y a).mp ha
  have he : t = x := by
    by_contra hn
    exact hb ((ht t).trans (if_neg hn))
  rw [he]

end
end PolymerGas.Cubical
