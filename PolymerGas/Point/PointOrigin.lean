import PolymerGas.Point.StaticPoint
import PolymerGas.Point.PointReference

/-! The choice of logarithm is real at zero sources, including the correction from the projected large families. -/

namespace PolymerGas.Point
open Gas Cubical Quantum ComplexConjugate Cluster ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem static_log_real {γ ε : ℝ} (hd : 3 ≤ D) (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    (h : Certified (N := N) β J K 0 0 M γ ε) :
    conj (reducedPointLog (N := N) β J K 0 0 M) = reducedPointLog (N := N) β J K 0 0 M := by
  let R := pointRemainder (N := N) β J K 0 0 M
  let z := smallWeight (N := N) β J K 0 0 M
  have hc : conj (clusterLog pointKernel z) = clusterLog pointKernel z :=
    point_cluster_real β J K M hd h.1
  have he := small_expansion (N := N) β J K 0 0 M hd h.1 h.2.2.1
  have hp : conj (partition pointKernel z) = partition pointKernel z := by
    have hh : Complex.exp (clusterLog pointKernel z) = partition pointKernel z := he.2.2.1
    rw [← hh,← Complex.exp_conj,hc]
  have hr : conj R = R := by
    have hh : normalizedPoint (N := N) β J K 0 0 M = partition pointKernel z * (1 + R) := h.2.2.2.1
    have hn := normalized_real β J K N M hb hj
    rw [hh,map_mul,hp,map_add,map_one] at hn
    exact add_left_cancel (mul_left_cancel₀ he.2.2.2.1 hn)
  have hs : HasSum (logTerm R) (Complex.log (1+R)) := h.2.2.2.2.2.2.2.1
  change conj (clusterLog pointKernel z + Complex.log (1+R)) = _
  rw [map_add,hc,← hs.tsum_eq,Complex.conj_tsum]
  change _ = clusterLog pointKernel z + Complex.log (1+R)
  rw [← hs.tsum_eq]
  exact congrArg (clusterLog pointKernel z + ·) (tsum_congr fun n => by simp [logTerm,hr])

end
end PolymerGas.Point
