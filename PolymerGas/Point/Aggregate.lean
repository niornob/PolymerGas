import PolymerGas.Point.Histories

/-! Group by the exact support and both Weyl powers before evaluating the global trace. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (σ : X.Col ((0:ℤ)+1+1))

abbrev Powers := X.Col ((0:ℤ)+1) × X.Col ((0:ℤ)+1)

def aggregate (u : ZMod M → Layer X) : Powers X := (xi X u, nu X u)

def fixedWeight (u : ZMod M → Layer X) :=
  if charge X u = l ∧ active X u = E then spatialWeight X β J K g f u σ else 0

def grouped (M : ℕ) [NeZero M] (p : Powers X) :=
  ∑ u : ZMod M → Layer X, if aggregate X u = p then fixedWeight X β J K g f l E σ u else 0

theorem grouped_norm (M : ℕ) [NeZero M] :
    (∑ p, ‖grouped X β J K g f l E σ M p‖) ≤
      ∑ u : ZMod M → Layer X, ‖fixedWeight X β J K g f l E σ u‖ := by
  unfold grouped
  refine (Finset.sum_le_sum (fun p _ => norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun u _ => by simp [apply_ite]

theorem sum_powers (M : ℕ) [NeZero M] (w : Powers X → ℂ) :
    (∑ p, grouped X β J K g f l E σ M p * w p) =
      ∑ u : ZMod M → Layer X, fixedWeight X β J K g f l E σ u * w (aggregate X u) := by
  simp only [grouped,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by simp [ite_mul]

theorem grouped_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      pointFactor X β J K =
    ∑ σ, ∑ l, ∑ E, ∑ p : Powers X, grouped X β J K g f l E σ M p *
      fiberTrace X 0 σ p.1 p.2 l := by
  rw [normalized_trace,Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [sum_powers X β J K g f _ _ z M (fun p => fiberTrace X 0 z p.1 p.2 _)]
  simp only [aggregate]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (X.cell ((0:ℤ)+1)))))
    (t := (Finset.univ : Finset (ZMod M → Layer X)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (X.Col 0)))
    (t := (Finset.univ : Finset (ZMod M → Layer X)))]
  exact Finset.sum_congr rfl fun u _ => by simp [fixedWeight,ite_mul,ite_and,characterFactor]

end
end PolymerGas.Point
