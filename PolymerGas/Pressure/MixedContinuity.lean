import PolymerGas.Activity.Suppression
import PolymerGas.Pressure.DiagonalBound

/-! The two-species cluster sum has a uniform geometric majorant at fixed volume. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)

theorem mixed_continuous {E : Type} [TopologicalSpace E] {U : Set E}
    (z : E → Electric T N D L k → ℂ) (w : E → Magnetic T N D L q → ℂ)
    (hz : ∀ i, ContinuousOn (fun s => z s i) U)
    (hw : ∀ i, ContinuousOn (fun s => w s i) U)
    (hk : ∀ s ∈ U, KP (pairKernel h (by omega) T N L)
      (Sum.elim (z s) (w s)) (Sum.elim siteSize siteSize)) :
    ContinuousOn (fun s => clusterLog (pairKernel h (by omega) T N L)
      (Sum.elim (z s) (w s))) U := by
  refine kp_continuous (pairKernel h (by omega) T N L) (Sum.elim siteSize siteSize)
    (fun s => Sum.elim (z s) (w s)) ?_ zero_lt_one ?_
    (mixed_symm separated separated _ separated_symm separated_symm)
    (mixed_bound separated separated _ (fun x y => (pairPhase_norm h (by omega) x y).le))
    (mixed_diag separated separated _ separated_irrefl separated_irrefl) hk
  · exact Sum.rec hz hw
  · rintro (x | x) <;> simp only [Sum.elim_inl,Sum.elim_inr,siteSize] <;>
      exact_mod_cast (Finset.card_pos.mpr (supp_nonempty x) : 1 ≤ (supp x).card)

end
end PolymerGas.Pressure
