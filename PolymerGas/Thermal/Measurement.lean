import PolymerGas.Thermal.MarkedTrace
import PolymerGas.Thermal.Mask
import PolymerGas.Thermal.StateLimit

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)
    (t : ℂ) (n : ℕ)

omit [NeZero N] in
theorem pick_product {ι : Type} [Fintype ι] (a b : ι → ZMod N) :
    (∏ i, pick a i (b i)) = if b = a then 1 else 0 := by
  by_cases h : b = a
  · simp [pick,h]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem single_trace (a : X.Col p) (b : X.Col (p+1+1)) :
    trace (Duality.syndrome X p a b * symStep X p J K g f t ^ (n+1)) =
      rawSum (unmarked X p J K g f t n) {(a,b)} := by
  rw [← test_outcome,← measured_trace,← raw_univ,rawSum,rawSum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => ?_
  rw [mask_weight,pick_product,pick_product,Set.mem_singleton_iff,Prod.ext_iff]
  split_ifs <;> simp_all

theorem event_trace (E : Set (X.Col p × X.Col (p+1+1))) :
    trace (event X p E * symStep X p J K g f t ^ (n+1)) =
      rawSum (unmarked X p J K g f t n) E := by
  rw [event,raw_split]
  simp only [Finset.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · exact single_trace X p J K g f t n a b
  · simp

theorem event_ratio {Y : Cellular (ZMod N)} {s : ℕ}
    (P : Duality.SpatialPair X Y p s) (β : ℝ) (E : Set (X.Col p × X.Col (p+1+1))) :
    let G := unmarked X p J K g f (↑(β/((n+1:ℕ):ℝ))) n
    trace (event X p E * symState X p J K g f β (n+1)) = rawSum G E / rawSum G Set.univ := by
  intro G
  rw [symState,normalize,Matrix.mul_smul,trace_smul,smul_eq_mul,symPower,
    event_trace,sym_trace,raw_univ,unmarked_trace X p J K g f _ P n,div_eq_inv_mul (rawSum G E)]

end
end PolymerGas.Thermal
