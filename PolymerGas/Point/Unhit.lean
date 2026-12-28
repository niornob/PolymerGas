import PolymerGas.Point.Histories

/-! The loss of static face energy is controlled by the union of the incident faces. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (u : ZMod M → Layer X)

theorem prod_cap {I : Type} [Fintype I] (S : Finset I) (x : ℝ) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ if i ∈ S then x else 1) :
    (∏ i, w i) ≤ x ^ S.card := by
  refine (Finset.prod_le_prod (fun i _ => hn i) (fun i _ => hw i)).trans ?_
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  simp

omit [NeZero N] in
theorem touched_card (E : Finset (X.cell ((0:ℤ)+1))) {C : ℕ}
    (hc : ∀ b, (Finset.univ.filter fun c => X.bd ((0:ℤ)+1) b c ≠ 0).card ≤ C) :
    (touched X E).card ≤ C * E.card := by
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => hc b)

omit [NeZero N] in
theorem face_budget (σ : X.Col ((0:ℤ)+1+1)) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    {β A : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hk : ∀ c, A ≤ K c) {C : ℕ}
    (hc : ∀ b, (Finset.univ.filter fun c => X.bd ((0:ℤ)+1) b c ≠ 0).card ≤ C) :
    (∏ c, ‖faceWeight β (K c) (σ c) (fun i => drift X u i c)‖) ≤
      Real.exp (-β*A) ^ ((occupied σ).card - C * (active X u).card) := by
  refine (prod_cap (occupied σ \ touched X (active X u)) (Real.exp (-β*A)) _
    (fun c => norm_nonneg _) ?_).trans ?_
  · intro c
    split
    · next h =>
      obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp h
      rw [no_drift X u c ((untouched_iff X u c).mpr ht),
        face_static β (K c) (Finset.mem_filter.mp hs).2]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hk c) (by linarith))
    · exact face_le_one hb (ha.trans (hk c)) _ _
  · refine pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha)) ?_
    exact (Nat.sub_le_sub_left (touched_card X _ hc) _).trans (Finset.le_card_sdiff _ _)

end
end PolymerGas.Point
