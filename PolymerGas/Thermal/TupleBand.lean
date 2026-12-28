import PolymerGas.Thermal.FillingBand

/-! Localize all positions of a connected tuple, including repeated
polymers. The radius also contains all blocks used by the local fillings. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {G : Grid X D L} {T : TimeBlocks M m} {d : Bool} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

def labelSize : Labels T N D L p q → ℕ :=
  Sum.elim (fun x => (supp x).card) (fun y => (supp y).card)

omit [NeZero N] in
theorem label_pos (x : Labels T N D L p q) : 0 < labelSize x := by
  rcases x with x|x <;> exact Finset.card_pos.mpr (supp_nonempty x)

omit [NeZero N] in
theorem label_cast (x : Labels T N D L p q) :
    (labelSize x : ℝ) = Sum.elim siteSize siteSize x := by cases x <;> rfl

theorem label_span (x : Labels T N D L p q) :
    ∀ i ∈ labelBand hp hq x, ∀ j ∈ labelBand hp hq x, Span (2*labelSize x+3) i j := by
  rcases x with x|x
  · exact band_width hp x
  · exact band_width hq x

include hq in
theorem tuple_band {n : ℕ}
    (u : ShortTuple (pairKernel h hp T N L) (Sum.elim siteSize siteSize) (L/8) n) :
    ∃ x : ZMod m, ∀ i, ∀ y ∈ labelBand hp hq (u.val i), Span (6*(L/8)) x y := by
  let A := fun i => labelBand hp hq (u.val i)
  let d := fun i => 2*labelSize (u.val i)+3
  have hn : (A 0).Nonempty := by
    unfold A
    cases u.val 0 with
    | inl x => exact band_nonempty hp x
    | inr x => exact band_nonempty hq x
  obtain ⟨x,hx⟩ := hn
  have hsum : (∑ i, labelSize (u.val i)) < L/8 := by
    have he := u.property.1
    simp_rw [← label_cast] at he
    exact_mod_cast he
  have hd : (∑ i, (d i + 1)) ≤ 6*(L/8) := by
    apply le_trans _ (Nat.mul_le_mul_left 6 hsum.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by unfold d; have := label_pos (u.val i); omega
  have hspan := spanning_bands A d u.property.2
    (fun i => label_span hp hq (u.val i))
    (fun e he => kernel_bands h hp hq _ _ (Finset.mem_filter.mp he).2) x 0 hx
  exact ⟨x,fun i y hy => (hspan i y hy).mono hd⟩

theorem band_short {L m : ℕ} (hm : 8 * L ≤ m) (hl : 0 < L) :
    2 * (2 * (6 * (L/8)) + 1) < m := by omega

end
end PolymerGas.Thermal
