import PolymerGas.Percolation.Critical

/-! Return to the original plaquette measure and bound the probability
of a nonzero image at the critical point, uniformly in the side length. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable (N p n : ℕ) [Fact N.Prime]

theorem critical_law (X : Cellular (ZMod N)) :
    oddsLaw (criticalOdds N) X p = prcm (threshold N) X p := by
  have hn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : N.Prime).pos : 0 < (N : ℝ))
  have ht : 0 < threshold N := Real.log_pos (by linarith)
  have hd := sub_pos.mpr (open_range (threshold N) ht.le).2
  rw [← oddsLaw_eq_prcm X p ht]
  have he : logOdds (openProb (threshold N)) = criticalOdds N := by
    unfold logOdds criticalOdds
    congr 1
    rw [div_eq_iff hd.ne', threshold, sd_identity _ hn.le]
    have h : 0 < 1 + Real.sqrt N := by linarith
    field_simp
    ring
  rw [he]

theorem middle_prcm_critical :
    let X := middle N p n
    let μ := prcm (threshold N) X p
    event μ (fun y => image X p y = ⊤) =
      Real.sqrt N ^ (2*(p+2)).choose (p+2) *
        (1 - event μ (fun y => image X p y ≠ ⊥)) := by
  dsimp only
  rw [← critical_law]
  exact middle_critical N p n

theorem middle_critical_lower :
    let X := middle N p n
    let μ := oddsLaw (criticalOdds N) X p
    let q := Real.sqrt N ^ (2*(p+2)).choose (p+2)
    1/2 ≤ q / (1+q) ∧ q / (1+q) ≤ event μ (fun y => image X p y ≠ ⊥) := by
  intro X μ q
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (Fact.out : N.Prime).one_le
  have hq : 1 ≤ q := one_le_pow₀ (Real.one_le_sqrt.mpr hn)
  have hd : 0 < 1+q := by linarith
  have he : event μ (fun y => image X p y = ⊤) ≤ event μ (fun y => image X p y ≠ ⊥) := by
    apply event_le (fun y => (oddsLaw_pos _ _ _ y).le)
    intro y hy hz
    have ha := (imageDim_full X p y).mpr hy
    have hb := (imageDim_zero X p y).mpr hz
    have hc : 0 < ambientDim X p := by
      rw [show X = middle N p n from rfl, middle_dimension]
      exact Nat.choose_pos (by omega)
    omega
  have eq : event μ (fun y => image X p y = ⊤) =
      q * (1 - event μ (fun y => image X p y ≠ ⊥)) := middle_critical N p n
  rw [eq] at he
  constructor
  · rw [le_div_iff₀ hd]
    linarith
  · rw [div_le_iff₀ hd]
    nlinarith

end
end PolymerGas.Gauge
