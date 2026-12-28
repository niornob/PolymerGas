import PolymerGas.Activity.Readout
import PolymerGas.Activity.Region

/-! A bound on the sum of absolute weights of fine cycles with a common
retained support. Horizontal and vertical durations may be different. -/

namespace PolymerGas.Activity
open Spacetime Cubical Quantum Gas
open scoped Classical
noncomputable section

variable {N M m k D P : ℕ} [NeZero M] [NeZero m] [NeZero N] {X : Cellular (ZMod N)}
    {p : ℤ} {t u : ZMod M → ℝ} {β ε Jmin s : ℝ}
    (F : Finset (ZMod m × X.cell (p+1+1)))
    (w : X.cell (p+1+1) → ZMod M → ZMod N → ℂ)

theorem horizontal_regroup (hM : m ≤ M) (hw : ∀ c, SliceBound t s (w c))
    (x : Spacetime.Col X (p+1) M) (hx : HorizontalOn F x) :
    (∏ c, ∏ i, ‖w c i (x (.inl (i,c)))‖) =
      ∏ j : ↥F, siteMass j.val.1 (w j.val.2) (readSite F x j) := by
  let W := fun j : ZMod m × X.cell (p+1+1) =>
    ∏ i ∈ slices M j.1, ‖w j.2 i (x (.inl (i,j.2)))‖
  let T := TimeBlocks.balanced M m hM
  calc
    _ = ∏ j, W j := by
      conv_rhs => rw [Fintype.prod_prod_type, Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro c _
      have he (b : ZMod m) : slices M b = Finset.univ.filter fun i => T.owner i = b := by
        ext i
        simp [slices_owner hM,T]
      simp only [W, he]
      exact (Finset.prod_fiberwise_of_maps_to
        (fun i (_ : i ∈ (Finset.univ : Finset (ZMod M))) => Finset.mem_univ (T.owner i))
        (fun i => ‖w c i (x (.inl (i,c)))‖)).symm
    _ = ∏ j ∈ F, W j := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      apply Finset.prod_eq_one
      intro i hi
      have hz : x (.inl (i,j.2)) = 0 := by
        by_contra hn
        exact hj ((hx _ _).mpr ⟨i,hi,hn⟩)
      rw [hz, (hw _).zero, norm_one]
    _ = _ := by
      rw [← Finset.prod_attach F W]
      apply Finset.prod_congr rfl
      intro j _
      exact (Finset.prod_attach (slices M j.val.1)
        (fun i => ‖w j.val.2 i (x (.inl (i,j.val.2)))‖)).symm

def fineWeight (d : Bool) (u : ZMod M → ℝ) (J : X.cell (p+1) → ℝ)
    (x : Spacetime.Col X (p+1) M) :=
  (∏ c, ∏ i, w c i (x (.inl (i,c)))) *
    ∏ a, ∏ i, magnetic (Wpar (u i) (J a)) (column d x a i)

omit [NeZero N] in
theorem fine_norm (d : Bool) (J : X.cell (p+1) → ℝ) (x : Spacetime.Col X (p+1) M) :
    ‖fineWeight w d u J x‖ =
      (∏ c, ∏ i, ‖w c i (x (.inl (i,c)))‖) * ∏ a, cost u (J a) (column d x a) := by
  simp only [fineWeight, norm_mul, norm_prod, column_product, cost, occupiedTime]

theorem fine_activity (d : Bool) (face : X.cell (p+1+1) → Finset (X.cell (p+1)))
    (R : X.cell (p+1) → Finset (ZMod m)) (J : X.cell (p+1) → ℝ)
    (hreg : Extended N D P ε Jmin β s) (hk : k ≤ max P (D-P))
    (ht : Durations m t β (duration ε Jmin)) (hu : Durations m u β (duration ε Jmin))
    (hJ : ∀ a, Jmin ≤ J a) (hw : ∀ c, SliceBound t s (w c))
    (hf : ∀ a c, X.bd (p+1) a c ≠ 0 → a ∈ face c) (hcard : ∀ c, (face c).card ≤ 2*k)
    (S : Finset (Spacetime.Col X (p+1) M))
    (hc : ∀ x ∈ S, (product X M).boundary p x = 0)
    (hh : ∀ x ∈ S, HorizontalOn F x) (hv : ∀ x ∈ S, VerticalOn F face R d x) :
    (∑ x ∈ S, ‖fineWeight w d u J x‖) ≤ (N * ε) ^ ((∑ a, (R a).card) + F.card) := by
  let b := fun j : ↥F => j.val.1
  let A := fun j : ↥F => face j.val.2
  let W := fun j : ↥F => w j.val.2
  have he {x y} (hx : x ∈ S) (hy : y ∈ S) (h : readSite F x = readSite F y)
      (a : X.cell (p+1)) : step d (column d x a) = step d (column d y a) := by
    funext i
    rw [cycle_step d x (hc x hx), cycle_step d y (hc y hy),
      read_eq F ht.blocks (hh x hx) (hh y hy) h]
  have hb := coarse_activity b A R J d W ht hu (hreg.duration_pos.trans_le hreg.cold)
    hreg.coupling.le hJ hreg.source (fun j => hw j.val.2) (fun j => hcard j.val.2)
    S (readSite F) (column d)
    (fun x hx y hy => read_inj F ht.blocks d (hh x hx) (hh y hy))
    (fun x hx => read_nonzero F (hh x hx)) (fun _ hx _ hy => he hx hy)
    (fun x hx => cycle_matches F d face hf R (hh x hx) (hv x hx) (hc x hx))
  rw [Fintype.card_coe] at hb
  refine le_trans (le_of_eq ?_) (hb.trans (hreg.coarse_bound hk _ _))
  apply Finset.sum_congr rfl
  intro x hx
  rw [fine_norm, horizontal_regroup F w ht.blocks hw x (hh x hx)]

end
end PolymerGas.Activity
