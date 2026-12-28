import PolymerGas.Point.TotalTests
import PolymerGas.Activity.RealWeights

/-! At zero source an occupied edge forces the whole field weight to vanish. -/

namespace PolymerGas.Point
open Gas Cubical Quantum ComplexConjugate
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)

theorem edge_zero_source {u : EdgeHistory N M} (h : u ≠ emptyHistory (Slots M) N) :
    edgeWeight β 0 0 u = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : Vpar (↑(β/M : ℝ)) (0 : ZMod N → ℂ) = fun _ => 1 := by
    funext j
    simp [Vpar,modes]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hs : sources M (0 : ZMod N → ℂ) 0 i = 0 := by cases i <;> rfl
  change amplitude (↑(β/M : ℝ)) _ (u i) = 0
  rw [hs]
  cases hu : u i with
  | none => exact (hi hu).elim
  | some e => rw [amplitude,he,Activity.coeff_one,sub_self]

theorem zero_source_inactive (M : ℕ) [NeZero M] {x : Field X}
    (h : fieldWeight X β J K 0 0 M x ≠ 0) (b : X.cell ((0:ℤ)+1)) :
    x (.inr (.inl b)) = 0 := by
  by_contra hb
  apply h
  rw [field_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  split
  · next hf =>
      have he := edge_zero_source β ((hf.2 b).1.mpr hb)
      unfold spatialWeight
      rw [Finset.prod_eq_zero (Finset.mem_univ b) he,mul_zero,zero_mul,zero_mul]
  · rfl

theorem zero_current (M : ℕ) [NeZero M] {x : Field X}
    (h : fieldWeight X β J K 0 0 M x ≠ 0) : (powersOf X x).2 = 0 := by
  funext b
  exact congrArg (fun m : Mark N => m.2.2) (zero_source_inactive X β J K M h b)

end
end PolymerGas.Point
