import PolymerGas.Thermal.Circuit
import PolymerGas.Thermal.DisjointTrace

namespace PolymerGas.Thermal
open Matrix Quantum Duality
open scoped Classical Kronecker ComplexOrder
noncomputable section

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] {N : ℕ} [NeZero N]
    {R : Finset I → Finset I} {ρ : Op N I}

/-- Only the individual backward support condition is imposed on the
circuit. Factorization of all separated expectations follows from it. -/
theorem circuit_trace (hρ : Prepared R ρ) (F : α → Op N I) (S : α → Finset I)
    (hs : ∀ i, OnSites (S i) (F i))
    (hd : ∀ i j, i ≠ j → Disjoint (R (S i)) (R (S j))) :
    trace ((Finset.univ.toList.map F).prod * ρ) = ∏ i, trace (F i * ρ) := by
  obtain ⟨_,X,A,fX,dX,fA,dA,e,U,P,_,hU,hV,hP,hr,ht⟩ := hρ
  choose B hb hB using fun i => hr (S i) (F i) (hs i)
  have hdis (i j) (h : i ≠ j) : Disjoint (B i) (B j) :=
    (hd i j h).mono (hb i) (hb j)
  rw [ht,pull_product e U hU hV,disjoint_trace P _ B hP hB hdis _ Finset.univ.nodup_toList,
    Finset.prod_map_toList]
  exact Finset.prod_congr rfl fun i _ => (ht (F i)).symm

theorem outcome_real {T : Op N I} (hρ : Density ρ) (ht : Tᴴ * T = 1)
    (hn : T ^ N = 1) (j : ZMod N) :
    trace (spectral T j * ρ) = (outcomeProb ρ T j : ℂ) := by
  have hh := posSemidef_conjTranspose_mul_self (spectral T j)
  rw [spectral_adjoint hn ht,spectral_idem hn] at hh
  have hi := (Complex.nonneg_iff.mp (Pressure.trace_pair_nonneg hh hρ.1)).2
  apply Complex.ext
  · rfl
  · simpa using hi.symm

theorem circuit_independent (hρ : Prepared R ρ) (n : ℕ) : IndependentOutcomes n R ρ := by
  intro T S ht hs hd j
  unfold joint
  rw [circuit_trace hρ _ S (fun i => hs i j) hd]
  have he (i) := outcome_real hρ.1 (ht i).1 (ht i).2 j
  simp only [he,← Complex.ofReal_prod,Complex.ofReal_re]

end
end PolymerGas.Thermal
