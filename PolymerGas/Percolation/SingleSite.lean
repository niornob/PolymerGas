import PolymerGas.Percolation.Association

/-! Opening a single plaquette adds at most one boundary generator.
The two possible ranks give the exact two possible weight ratios. -/
namespace PolymerGas.Gauge
open scoped Classical
open Function
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)
    (c : X.cell (p+1+1))

theorem columnSpace_update :
    columnSpace X p (update y c true) = columnSpace X p (update y c false) ⊔
      Submodule.span (ZMod N) ({fun i => X.bd (p+1) i c} : Set (X.Col (p+1))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i.val = c
    · apply Submodule.mem_sup_right
      apply Submodule.subset_span
      exact Set.mem_singleton_iff.mpr (by unfold boundaryColumn; rw [h])
    · apply Submodule.mem_sup_left
      apply Submodule.subset_span
      refine ⟨⟨i.val, ?_⟩,rfl⟩
      simpa [update_of_ne h] using i.property
  · apply sup_le
    · apply columnSpace_mono
      intro j
      by_cases h : j = c
      · subst j
        simp
      · simp [h]
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = _)
      exact Submodule.subset_span
        (show _ ∈ Set.range (boundaryColumn X p (update y c true)) from
          ⟨⟨c, update_self _ _ _⟩,rfl⟩)

theorem openCount_update :
    openCount X p (update y c true) = openCount X p (update y c false) + 1 := by
  have h (i : X.cell (p+1+1)) :
      (if update y c true i then 1 else 0 : ℕ) =
        (if update y c false i then 1 else 0) + (if i = c then 1 else 0) := by
    by_cases hi : i = c
    · subst i
      simp
    · simp [hi]
  simp only [openCount, h, Finset.sum_add_distrib]
  simp

variable [Fact N.Prime]

theorem openRank_columnSpace (a : OpenSet X p) :
    openRank X p a = Module.finrank (ZMod N) (columnSpace X p a) :=
  congrArg (fun S : Submodule (ZMod N) (X.Col (p+1)) => Module.finrank (ZMod N) S)
    (columnSpace_eq_range X p a).symm

theorem openRank_update :
    let r := openRank X p (update y c false)
    let s := openRank X p (update y c true)
    s = r ∨ s = r + 1 := by
  simp only [openRank_columnSpace]
  rw [columnSpace_update]
  let A := columnSpace X p (update y c false)
  let v : X.Col (p+1) := fun i => X.bd (p+1) i c
  let B := Submodule.span (ZMod N) ({v} : Set (X.Col (p+1)))
  have hb : Module.finrank (ZMod N) B ≤ 1 := by
    simpa using (finrank_span_le_card (R := ZMod N) ({v} : Set (X.Col (p+1))))
  have he := Submodule.finrank_sup_add_finrank_inf_eq A B
  have ha := Submodule.finrank_mono (show A ≤ A ⊔ B from le_sup_left)
  change Module.finrank (ZMod N) ↥(A ⊔ B) = Module.finrank (ZMod N) A ∨
    Module.finrank (ZMod N) ↥(A ⊔ B) = Module.finrank (ZMod N) A + 1
  omega

theorem betti_update :
    let b := betti X p (update y c true)
    let a := betti X p (update y c false)
    a = b ∨ a = b + 1 := by
  have hr := openRank_update X p y c
  have h₁ := betti_add_openRank X p (update y c true)
  have h₀ := betti_add_openRank X p (update y c false)
  dsimp only at hr ⊢
  omega

theorem oddsWeight_update (u : ℝ) :
    let a := oddsWeight u X p (update y c false)
    let b := oddsWeight u X p (update y c true)
    b = Real.exp u * a ∨ b = Real.exp (u - Real.log N) * a := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fact.out : N.Prime).pos
  dsimp only [oddsWeight]
  rw [openCount_update, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  rcases betti_update X p y c with h | h
  · left
    rw [h]
    ring
  · right
    rw [h, pow_succ, Real.exp_sub, Real.exp_log hn]
    field_simp

end
end PolymerGas.Gauge
