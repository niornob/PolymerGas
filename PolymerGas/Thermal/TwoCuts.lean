import PolymerGas.Trace.Cut

namespace PolymerGas.Thermal
open Matrix Trace
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem two_cut_path (U V T : Matrix I I ℂ) (n : ℕ) (r t : I) :
    (U * (V * T ^ n)) r t = ∑ q : Fin (n+1) → I, ∏ i : Fin (n+2),
      (if i = 0 then U else if i = 1 then V else T)
        (Fin.cons (α := fun _ => I) r q i) (Fin.snoc (α := fun _ => I) q t i) := by
  rw [Matrix.mul_apply]
  conv_rhs => rw [split_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [cut_path_power, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
  have hs (i : Fin (n+1)) : i.succ = 1 ↔ i = 0 := by
    change i.succ = (0 : Fin (n+1)).succ ↔ i = 0
    exact Fin.succ_inj
  simp [hs]

theorem cyclic_pair (U V T : Matrix I I ℂ) (n : ℕ) :
    trace (U * V * T ^ n) =
      ∑ s : ZMod (n+2) → I, ∏ i : ZMod (n+2),
        (if i = 0 then U else if i = 1 then V else T) (s i) (s (i+1)) := by
  rw [mul_assoc]
  change (∑ r, (U * (V * T ^ n)) r r) =
    ∑ s : Fin (n+2) → I, ∏ i : Fin (n+2),
      (if i = 0 then U else if i = 1 then V else T) (s i) (s (i+1))
  rw [split_sum]
  simp_rw [two_cut_path, Fin.snoc_eq_cons_rotate, finRotate_succ_apply]

end
end PolymerGas.Thermal
