import PolymerGas.Activity.Interaction
import PolymerGas.Activity.PairPhase
import PolymerGas.Cluster.MixedKP

/-! The two species each use at most half the row budget. An arbitrary
modulus is allowed, since local linking requires no linear splitting. -/

namespace PolymerGas.Activity
open Cubical Cluster
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}

def separated {X : Cellular (ZMod N)} {G : Grid X D L} {d : Bool}
    (x y : Small G T d p) :=
  (G.fineContact T d (p+1)).Apart x.val y.val

omit [NeZero N] in
theorem separated_symm {X : Cellular (ZMod N)} {G : Grid X D L} {d : Bool} :
    Symmetric (separated (G := G) (T := T) (d := d) (p := p)) := by
  intro x y h i j hi hj he
  exact h j i hj hi ((G.fineContact T d (p+1)).symm he)

omit [NeZero N] in
theorem separated_irrefl {X : Cellular (ZMod N)} {G : Grid X D L} {d : Bool}
    (x : Small G T d p) : ¬ separated x x :=
  (G.fineContact T d (p+1)).not_apart_self x.property.2.1

def siteSize {X : Cellular (ZMod N)} {G : Grid X D L} {d : Bool}
    (x : Small G T d p) : ℝ := (supp x).card

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (z : Electric T N D L p → ℂ) (v : Magnetic T N D L q → ℂ)
    [Fintype (Electric T N D L p)] [Fintype (Magnetic T N D L q)]
    {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D)
    (he : RootBound supp z D b) (hm : RootBound supp v D b)

abbrev pairKernel (T : TimeBlocks M m) (N L : ℕ) [NeZero L] [NeZero N] :=
  Gas.zeta (α := Electric T N D L p) (β := Magnetic T N D L q)
    separated separated (pairPhase h hp)

private theorem disk_diff {a : ℂ} (ha : ‖1+a‖ ≤ 1) : ‖a‖ ≤ 2 := by
  have hh := norm_sub_le (1+a) (1 : ℂ)
  rw [add_sub_cancel_left, norm_one] at hh
  linarith

include hq hb ht he hm in
theorem rooted_kp :
    KP (pairKernel h hp T N L) (Sum.elim z v) (Sum.elim siteSize siteSize) := by
  let K := pairKernel h hp T N L
  have bound : ∀ i j, ‖K i j‖ ≤ 2 := fun i j => disk_diff
    (mixed_bound separated separated (pairPhase h hp)
      (fun a c => (pairPhase_norm h hp a c).le) i j)
  intro x
  rw [Fintype.sum_sum_type]
  have row {k : ℤ} (A : Finset (Site D L k m))
      (hr : ∀ i, ‖K x (.inl i)‖ ≠ 0 → Reaches A (supp i))
      (hs : ∀ i, ‖K x (.inr i)‖ ≠ 0 → Reaches A (supp i)) :
      (∑ i, ‖K x (.inl i)‖ * ‖z i‖ * Real.exp (2 * siteSize i)) +
      (∑ i, ‖K x (.inr i)‖ * ‖v i‖ * Real.exp (2 * siteSize i)) ≤ (A.card : ℝ) := by
    exact (add_le_add (interaction_sum supp z A he hb ht Finset.univ
      (fun i => ‖K x (.inl i)‖) (fun i _ => bound _ _) (fun i _ => hr i))
      (interaction_sum supp v A hm hb ht Finset.univ
      (fun i => ‖K x (.inr i)‖) (fun i _ => bound _ _) (fun i _ => hs i))).trans_eq
        (add_halves _)
  cases x with
  | inl a =>
    apply row (supp a)
    · intro i hi
      apply touch_reaches
      intro ha
      exact hi (by simp [K,pairKernel,Gas.zeta,show separated a i from ha])
    · intro i hi
      exact reaches_magnetic h hp hq a i (fun ha => hi (by simp [K,pairKernel,Gas.zeta,ha]))
  | inr a =>
    apply row (supp a)
    · intro i hi
      exact reaches_electric h hp i a (fun ha => hi (by simp [K,pairKernel,Gas.zeta,ha]))
    · intro i hi
      apply touch_reaches
      intro ha
      exact hi (by simp [K,pairKernel,Gas.zeta,show separated a i from ha])

end
end PolymerGas.Activity
