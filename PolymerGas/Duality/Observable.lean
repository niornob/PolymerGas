import PolymerGas.Duality.OperatorMap
import PolymerGas.Duality.LinearExp
import PolymerGas.Quantum.Twists

/-! Spectral labels, exponentials and thermal trace pairings. -/
namespace PolymerGas.Duality.BasisMap
open Matrix Quantum
open scoped Matrix.Norms.Operator
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : BasisMap I J) (d : ℕ) {N : ℕ} [NeZero N]

theorem exchange_average (A : Matrix I I ℂ) :
    B.exchange d (average N A) = average N (B.exchange d A) := by
  simp only [average, map_smul, map_sum, exchange_pow]

theorem exchange_spectral (A : Matrix I I ℂ) (j : ZMod N) :
    B.exchange d (spectral A j) = spectral (B.exchange d A) j := by
  simp only [spectral, map_smul, map_sum, exchange_pow]

theorem exchange_twist (A : Matrix I I ℂ) (τ K : ℂ) (j : ZMod N) :
    B.exchange d (twist A τ K j) = twist (B.exchange d A) τ K j := by
  simp only [twist, map_sum, map_smul, exchange_spectral]

theorem exchange_exp (A : Matrix I I ℂ) :
    B.exchange d (NormedSpace.exp A) = NormedSpace.exp (B.exchange d A) :=
  linear_exp _ (B.exchange_pow d) A

theorem gibbs_trace (A H : Matrix I I ℂ) (β : ℂ) :
    trace (B.exchange d A * NormedSpace.exp ((-β) • B.exchange d H)) =
      trace (A * NormedSpace.exp ((-β) • H)) := by
  rw [← map_smul, ← exchange_exp, trace_pair]

theorem partition_trace (H : Matrix I I ℂ) (β : ℂ) :
    trace (NormedSpace.exp ((-β) • B.exchange d H)) =
      trace (NormedSpace.exp ((-β) • H)) := by
  rw [← map_smul, ← exchange_exp, exchange_trace]

end
end PolymerGas.Duality.BasisMap
