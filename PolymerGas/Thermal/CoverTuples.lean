import PolymerGas.Thermal.TupleEquiv
import PolymerGas.Thermal.TailCriterion

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Cluster
variable {b B a r N D L k q n : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {c : ZMod B} {C : TimeCover b B a}
    (h : (k : ℤ)+1+1+(q+1)+1 = D)

variable (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

theorem cover_tuples (C : TimeCover b B a) (hb : 8*L ≤ b) (n : ℕ) :
    TwoLifts (equalKernel h b a N L) (equalWeights h u t b a)
      (Sum.elim siteSize siteSize) (equalKernel h B a N L) (equalWeights h u t B a)
      (Sum.elim siteSize siteSize) (L/8) n := by
  obtain ⟨e,he⟩ := tuple_equiv (N := N) (n := n) h C hb
  have hr := radius_fits (NeZero.pos L) hb
  exact ⟨e,fun i w => ⟨fun j => (he i w j).activity h u t (by omega),
    fun j k => (he i w j).kernel h (by omega) (by omega) (he i w k) hr⟩⟩

theorem circle_lifts (a : ℕ) [NeZero a] : CircleLifts h u t a :=
  cover_tuples h u t (TimeCover.ofDouble (b := 8*L) (B := 16*L) (a := a) (by omega)) le_rfl

theorem lifts_in_range (τ : ℝ) : LiftsInRange h u τ :=
  fun a _ δ _ => circle_lifts h u δ a

end
end PolymerGas.Thermal
