import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

namespace PolymerGas.Pressure

theorem join_series {a b : ℕ → ℂ} {z w : ℂ} (ha : HasSum a z) (hb : HasSum b w)
    (hna : Summable (fun n => ‖a n‖)) (hnb : Summable (fun n => ‖b n‖)) :
    HasSum (Sum.elim a b) (z + w) ∧ Summable (fun i => ‖Sum.elim a b i‖) := by
  constructor
  · exact HasSum.sum (f := Sum.elim a b) ha hb
  · exact Summable.sum (fun i : ℕ ⊕ ℕ => ‖Sum.elim a b i‖) hna hnb

end PolymerGas.Pressure
