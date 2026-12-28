import PolymerGas.Activity.Grid
import PolymerGas.Activity.Degree

/-! The rooted estimate counts retained supports only after summing all
fine histories, including the labels of omitted sites. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

private theorem sites_rooted {I R : Type} [Fintype I] [Zero R] (B : Gas.Contact I)
    (x : I → R) (r : I) (hc : B.Connected x) (hr : r ∈ sites x) : B.Rooted r (sites x) :=
  B.rooted_support r x hc ((mem_sites r).mp hr)

variable {N M m D L P : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {p : ℤ} {t u : ZMod M → ℝ} {β ε Jmin s : ℝ}
    (G : Grid X D L) (d : Bool) (J : X.cell (p+1) → ℝ)
    (w : X.cell (p+1+1) → ZMod M → ZMod N → ℂ)
    (hg : ∀ q, Function.Bijective (G.coord q)) (hreg : Extended N D P ε Jmin β s)
    (hk : (p+1+1).toNat ≤ max P (D-P))
    (ht : Durations m t β (duration ε Jmin)) (hu : Durations m u β (duration ε Jmin))
    (hJ : ∀ a, Jmin ≤ J a) (hw : ∀ c, SliceBound t s (w c))

include hg hreg hk ht hu hJ hw

theorem support_activity (S : Finset (Spacetime.Col X (p+1) M))
    (hc : ∀ x ∈ S, (product X M).boundary p x = 0)
    (U : Finset (Site D L (p+1) m)) (ho : ∀ x ∈ S, occupied G ht.blocks d x = U) :
    (∑ x ∈ S, ‖fineWeight w d u J x‖) ≤ (N * ε) ^ U.card := by
  rw [← split_card G U hg]
  exact fine_activity (horizontals G U) w d (gridFaces G) (verticals G U) J hreg hk ht hu hJ hw
    (fun a c h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.faces _ a c h⟩)
    (gridFaces_card G (hg _).1) S hc
    (fun x hx => horizontal_support G U ht.blocks d hg (ho x hx))
    (fun x hx => vertical_support G U ht.blocks d hg (ho x hx))

theorem rooted_activity (S : Finset (Spacetime.Col X (p+1) M))
    (hc : ∀ x ∈ S, (product X M).boundary p x = 0)
    (hconn : ∀ x ∈ S, (G.fineContact (TimeBlocks.balanced M m ht.blocks) d (p+1)).Connected x)
    (r : Site D L (p+1) m) (n : ℕ) (hn : 1 ≤ n)
    (ho : ∀ x ∈ S, r ∈ occupied G ht.blocks d x ∧ (occupied G ht.blocks d x).card = n) :
    (∑ x ∈ S, ‖fineWeight w d u J x‖) ≤
      (3 * Real.exp 1 * 6^D) ^ (n-1) * (N * ε) ^ n := by
  let f := fun x : Spacetime.Col X (p+1) M => occupied G ht.blocks d x
  let B := blockContact D L (p+1) m
  have hr (U) (hU : U ∈ S.image f) : B.Rooted r U ∧ U.card = n := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hU
    have hh := G.history_connected _ d (hconn x hx)
    let z := G.history (TimeBlocks.balanced M m ht.blocks) d x
    have hu : r ∈ sites (retained z) := (ho x hx).1
    exact ⟨sites_rooted B (retained z) r (retained_connected hh) hu, (ho x hx).2⟩
  let enc : ↥(S.image f) → B.RootSets r n := fun U => ⟨U.val,hr _ U.property⟩
  have hi : Function.Injective enc := fun _ _ h => Subtype.ext (congrArg (fun z : B.RootSets r n => z.val) h)
  have he := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_coe] at he
  have hb : ((S.image f).card : ℝ) ≤ (3 * Real.exp 1 * 6^D) ^ (n-1) := by
    refine le_trans (Nat.cast_le.mpr he) ((B.rooted_support_count r (block_degree D L m (p+1)) n hn).trans_eq ?_)
    push_cast
    ring
  have maps : ∀ x ∈ S, f x ∈ S.image f := fun x hx => Finset.mem_image_of_mem f hx
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _ ∈ S.image f, (N * ε) ^ n := by
      refine Finset.sum_le_sum fun U hU => ?_
      rw [← (hr U hU).2]
      exact support_activity G d J w hg hreg hk ht hu hJ hw _
        (fun x hx => hc x (Finset.mem_filter.mp hx).1) U
        (fun _ hx => (Finset.mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (pow_nonneg hreg.small.1.le _)

end
end PolymerGas.Activity
