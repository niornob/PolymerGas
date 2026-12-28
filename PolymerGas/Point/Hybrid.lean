import PolymerGas.Point.FaceRoots
import PolymerGas.Point.UniformRoots

/-! The sufficient region for the point-charge endpoint in dimension at least three. The degree parameter is independent of the volume. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N Δ D : ℕ} [NeZero N] {q x u : ℝ}

def sitesPerCell (D : ℕ) := 1 + D + D.choose 2
def interactionCost (Δ D : ℕ) : ℝ := 4 * (1+(Δ:ℝ)) * 17^D * sitesPerCell D

def vertexQ (q : ℝ) := vertexRate q (gamma q) (tilt q)
def faceX (N Δ D : ℕ) (q x : ℝ) := faceRate N Δ D (tilt q) x
def edgeU (N Δ D : ℕ) (q x u : ℝ) :=
  edgeRate N Δ D (tilt q) (eta Δ q) (edgePenalty D u x)

def staticLimit (N Δ D : ℕ) (q : ℝ) :=
  min (1 / ((2:ℝ)^(Δ+D) * N * Real.exp 2 * tilt q))
    (1 / ((1+4*interactionCost Δ D) * 2^D * treeRate Δ * N * Real.exp 2))

def sourceLimit (N Δ D : ℕ) (q x : ℝ) :=
  eta Δ q * x^(2*(D-1)) / ((2:ℝ)^(Δ+D) * (N:ℝ)^2 * Real.exp 2 * tilt q) *
    (gamma q / (4 * interactionCost Δ D * prefactor N (eta Δ q) (vertexQ q) (faceX N Δ D q x)
      + gamma q))

def faceSum (N Δ D : ℕ) (x : ℝ) := pureRate N Δ D x / (1 - pureRate N Δ D x)
def edgeSum (N Δ D : ℕ) (q x u : ℝ) :=
  activeSum N (eta Δ q) (vertexQ q) (faceX N Δ D q x) (edgeU N Δ D q x u)

structure Hybrid (N Δ D : ℕ) (q x u : ℝ) : Prop where
  dimension : 3 ≤ D
  degree : 0 < Δ
  ratio : 0 < q ∧ q < 1
  static : 0 < x ∧ x < staticLimit N Δ D q
  source : 0 ≤ u ∧ u < sourceLimit N Δ D q x

theorem cost_pos (Δ D : ℕ) : 0 < interactionCost Δ D := by
  unfold interactionCost sitesPerCell
  positivity

theorem static_bounds (hq : 0 < q) (hl : q < 1) (hx : 0 < x)
    (hs : x < staticLimit N Δ D q) :
    faceX N Δ D q x < 1 ∧ pureRate N Δ D x < 1 ∧
      interactionCost Δ D * faceSum N Δ D x < 1/4 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht := (tilt_range hq hl).2.2.1
  have ht' : 0 < tilt q := by linarith
  have hd : 0 < treeRate Δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc := cost_pos Δ D
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂
  have hy : (1 + 4 * interactionCost Δ D) * pureRate N Δ D x < 1 := by
    refine lt_of_eq_of_lt ?_ h₂
    unfold pureRate
    ring
  have hy₀ : 0 < pureRate N Δ D x := by unfold pureRate; positivity
  have hy' : pureRate N Δ D x < 1 := by nlinarith
  refine ⟨?_,hy',?_⟩
  · rw [mul_comm] at h₁
    exact h₁
  · rw [faceSum,← mul_div_assoc,div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

end
end PolymerGas.Point
