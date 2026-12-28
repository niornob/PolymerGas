import PolymerGas.Activity.Regrouped

/-! Only pairs of labels with nonzero activities affect the reality of the connected sum. -/

namespace PolymerGas.Activity
open Cluster ComplexConjugate
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {K : I → I → ℂ} {z : I → ℂ}

omit [Fintype I] in
theorem connected_real {n : ℕ} (u : Fin n → I) (hz : ∀ i, conj (z i) = z i)
    (hk : ∀ i j, z i ≠ 0 → z j ≠ 0 → conj (K i j) = K i j) :
    conj (connectedWeight K z u) = connectedWeight K z u := by
  by_cases hu : ∀ i, z (u i) ≠ 0
  · have he (e : Fin n × Fin n) : conj (edgeWeight K u e) = edgeWeight K u e :=
      hk _ _ (hu e.1) (hu e.2)
    simp only [connectedWeight,phi,map_mul,map_prod,hz]
    split <;> simp only [map_zero,map_sum,map_prod,he]
  · push Not at hu
    obtain ⟨i,hi⟩ := hu
    rw [connectedWeight,Finset.prod_eq_zero (Finset.mem_univ i) hi,zero_mul,map_zero]

theorem cluster_real (hz : ∀ i, conj (z i) = z i)
    (hk : ∀ i j, z i ≠ 0 → z j ≠ 0 → conj (K i j) = K i j) :
    conj (clusterLog K z) = clusterLog K z := by
  rw [clusterLog,Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [logCoeff,map_mul,map_inv₀,map_natCast,connectedSum,map_sum,
    connected_real (K := K) (z := z) _ hz hk]

theorem regrouped_real {a : I → ℝ} {D L m : ℕ} {Z : ℂ}
    (h : Stable K z a D L m Z) (hl : errorBound D m L ≤ 1 / 2)
    (hZ : conj Z = Z) (hz : ∀ i, conj (z i) = z i)
    (hk : ∀ i j, z i ≠ 0 → z j ≠ 0 → conj (K i j) = K i j) :
    conj (regrouped K z Z) = regrouped K z Z := by
  have hc := cluster_real hz hk
  have hr : conj (remainder K z Z) = remainder K z Z := by
    rw [remainder, ← h.1.2.2.1, map_sub, map_div₀, hZ, ← Complex.exp_conj,hc,map_one]
  have hs := (h.expansion hl).2.2.2.1
  rw [regrouped,map_add,hc,← hs.tsum_eq,Complex.conj_tsum]
  congr 1
  exact tsum_congr fun n => by simp [logTerm,hr]

end
end PolymerGas.Activity
