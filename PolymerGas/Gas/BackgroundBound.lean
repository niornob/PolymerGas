import PolymerGas.Gas.Positive

/-! The background estimate needs no field structure or choice of extension. -/

namespace PolymerGas.Gas
open Contact
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
  (Y : Dual X) (p : ℤ)
  (a : (Y.presentation p).Cycle) (b : (X.presentation p).Cycle)
  (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
  (G : Contact (Y.cell (p+1+1))) (H : Contact (X.cell (p+1)))

def polymerM (i : G.Polymer (Y.bd (p+1+1))) : ℂ :=
  wtM W (Y.vartheta (p+1+1) i.val)

def polymerE (j : H.Polymer (X.bd p)) : ℂ := wtE V j.val

def fixedTerm (s : G.Family (Y.bd (p+1+1))) (t : H.Family (X.bd p)) : ℂ :=
  (∏ i ∈ s.val, polymerM Y p W G i) * (∏ j ∈ t.val, polymerE (X := X) p V H j) *
    phase Y p a b (assemble s).val (assemble t).val

theorem phase_le (x : Y.Col (p+1+1)) (y : X.Col (p+1)) :
    ‖phase Y p a b x y‖ ≤ 1 := by
  unfold phase
  split
  · split <;> simp
  · simp

theorem fixed_dominated :
    Dominated (polymerM Y p W G) (polymerE (X := X) p V H) (fixedTerm Y p a b W V G H) := by
  intro s t
  rw [fixedTerm, norm_mul, norm_mul, norm_prod, norm_prod]
  exact mul_le_of_le_one_right (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    (phase_le Y p a b _ _)

variable [Fintype (G.Family (Y.bd (p+1+1)))] [Fintype (H.Family (X.bd p))]

theorem fixed_sum (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p a.val b.val W V = ∑ s, ∑ t, fixedTerm Y p a b W V G H s t :=
  families Y p a b W V hm he hw hv

theorem background_le (hm : G.LocalRows (Y.bd (p+1+1))) (he : H.LocalRows (X.bd p))
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    ‖normalized Y p a.val b.val W V‖ ≤ positive (polymerM Y p W G) * positive (polymerE (X := X) p V H) := by
  rw [fixed_sum Y p a b W V G H hm he hw hv]
  exact dominated_le _ _ _ (fixed_dominated Y p a b W V G H)

end
end PolymerGas.Gas
