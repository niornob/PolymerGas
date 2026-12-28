import PolymerGas.Pressure.MainSquare
import PolymerGas.Pressure.MainPoint
import PolymerGas.Pressure.MainMagnetic
import PolymerGas.Pressure.MainExtended
import PolymerGas.Pressure.UniformMajorant
import PolymerGas.Pressure.CompactLimits

/-! Theorem 4.3. In the cubical files the qudits live on cells of
degree p+1. Thus the paper's P is 1 at the electric endpoint and k+2
for two extended species. A denotes the lower coupling bound for the
heavy species, B the common upper bound. -/

namespace PolymerGas.Pressure
open Point Activity
open scoped Classical
noncomputable section

/-- The two inequalities from the point-charge appendix, with the
actual lattice degree and the static weight exp(−β A). -/
def PointRegion (N D : ℕ) (β A B s : ℝ) : Prop :=
  let q := ratio N β B
  let x := Real.exp (-β*A)
  x < staticLimit N (spatialDegree D) D q ∧
  Real.exp (β*s)-1 < sourceLimit N (spatialDegree D) D q x

/-- The conclusions in the three dimension ranges of Definition 4.2.
Each thermodynamic statement includes finite and quantum pressures,
absolute convergence and the locally uniform periodic limits. -/
structure NeutralPressure (N : ℕ) [NeZero N] (β B s : ℝ) : Prop where
  square : Real.exp (β*s)-1 < squareLimit N squareDegree (ratio N β B) →
    Thermodynamic (squareFamily (N := N) β B) β s
  endpoints : ∀ (D : ℕ) (A : ℝ), 3 ≤ D → 0 < A → PointRegion N D β A B s →
    Thermodynamic (pointFamily (N := N) (D := D) β A B B) β s ∧
    ∀ (p : ℕ) (hd : p+1+(0+1) = D),
      Thermodynamic (magneticFamily (N := N) hd β A B B) β s
  extended : ∀ (D k : ℕ) (ε A : ℝ) (h : Extended N D (k+2) ε A β s), A ≤ B →
    let m := ⌊β / duration ε A⌋₊
    letI : NeZero m := ⟨(floor_ready h).1.ne'⟩
    Thermodynamic (extendedFamily (N := N) (D := D) (k := k) (m := m) β A B) β s ∧
      Suppression N D k m β A s

/-- Theorem 4.3, neutral pressure and bounds on clusters. -/
theorem low_activity_region (N : ℕ) [NeZero N] {β B s : ℝ}
    (hb : 0 < β) (hB : 0 < B) (hs : 0 ≤ s) : NeutralPressure N β B s := by
  have hq := ratio_strict (N := N) hb hB
  have hu := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb.le hs))
  constructor
  · intro h
    exact square_stability hb hB.le hs ⟨square_degree_pos,hq,hu,h⟩
  · intro D A hd ha h
    have hh : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1) :=
      ⟨hd,spatial_degree_pos (by omega),hq,⟨Real.exp_pos _,h.1⟩,hu,h.2⟩
    exact ⟨point_stability hb ha.le hB.le hs hh,
      fun _ hdim => magnetic_stability hdim hb ha.le hB.le hs hh⟩
  · intro D k ε A h hab
    letI : NeZero ⌊β / duration ε A⌋₊ := ⟨(floor_ready h).1.ne'⟩
    exact ⟨extended_stability h rfl hab,extended_suppression h rfl⟩

end
end PolymerGas.Pressure
