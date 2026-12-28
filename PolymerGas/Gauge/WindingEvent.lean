import PolymerGas.Gauge.Events
import PolymerGas.Gauge.Defects
import PolymerGas.Gas.Components

/-! On a surjective open set every cocycle supported on the measured
defects is exact. Apply this separately to each connected component. -/
namespace PolymerGas.Gauge
open Gas
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)

def winding (b : X.Col (p+1+1)) : Prop :=
  ∃ z : X.Col (p+1+1), X.d (p+1+1) z = 0 ∧
    (∀ i, b i = 0 → z i = 0) ∧ z ∉ LinearMap.range (X.d (p+1))

theorem flat_no_winding (y : OpenSet X p) (φ : X.Col (p+1))
    (hf : φ ∈ flat X p y) (hs : image X p y = ⊤) :
    ¬ winding X p (X.d (p+1) φ) := by
  rintro ⟨z,hz,hsub,hn⟩
  apply hn
  apply (on_surjective X p y z hz hs).mp
  refine ⟨0, ?_⟩
  rw [map_zero]
  funext i
  rw [target, hsub _ ((flat_iff X p y φ).mp hf i.val i.property), neg_zero]
  rfl

private theorem ite_total {I : Type} [Fintype I] (P : Prop) [Decidable P] (f : I → ℝ) :
    (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
  by_cases h : P <;> simp [h]

theorem winding_bound (ht : 0 ≤ t) (E : X.Col (p+1+1) → Prop)
    (he : ∀ φ, E (X.d (p+1) φ) → winding X p (X.d (p+1) φ)) :
    event (law X p (fun _ => 1) t) (fun φ => E (X.d (p+1) φ)) ≤ 1 - ontoProb t X p := by
  rw [ontoProb, ← event_compl (open_total t X p), event, event]
  simp only [← field_marginal, ← open_marginal, ite_total]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro φ _
  by_cases h : E (X.d (p+1) φ)
  · rw [if_pos h]
    split
    · exact le_rfl
    · next hy =>
      have hn : φ ∉ flat X p y := fun hf =>
        flat_no_winding X p y φ hf (not_not.mp hy) (he φ h)
      rw [jointLaw, raw_flat, if_neg hn, zero_div]
  · rw [if_neg h]
    split
    · exact joint_nonneg t X p ht φ y
    · exact le_rfl

theorem event_fiber (K : X.cell (p+1+1) → ℝ) (E : X.Col (p+1+1) → Prop) :
    event (defectLaw X p K t) E =
      event (law X p K t) (fun φ => E (X.d (p+1) φ)) := by
  unfold event
  simp only [← fiber_law, ite_total]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Finset.sum_eq_single (X.d (p+1) φ)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end
end PolymerGas.Gauge
