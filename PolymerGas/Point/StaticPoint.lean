import PolymerGas.Point.QuietReal
import PolymerGas.Point.PointStable
import PolymerGas.Activity.RealCluster

/-! The small logarithm is real at zero sources. A nonzero static weight carries no current and its chosen surface is zero. -/

namespace PolymerGas.Point
open Gas Cubical Quantum ComplexConjugate Cluster ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem static_current (x : SmallLabel N D L) (hx : smallWeight β J K 0 0 M x ≠ 0) :
    current x.val = 0 :=
  zero_current (torus (ZMod N) D L) β J K M (x := x.val)
    (fun h => hx (by rw [smallWeight,h,zero_mul]))

theorem static_surface (x : SmallLabel N D L) (hx : smallWeight β J K 0 0 M x ≠ 0)
    (F : Fillings x.val) : F.surface = 0 := by
  funext c
  by_contra hn
  obtain ⟨b,hb,_⟩ := F.atFace c hn
  exact hb (congrFun (static_current β J K M x hx) b)

theorem small_real (hd : 3 ≤ D) (hl : 16 ≤ L) (x : SmallLabel N D L) :
    conj (smallWeight β J K 0 0 M x) = smallWeight β J K 0 0 M x := by
  by_cases hx : smallWeight β J K 0 0 M x = 0
  · rw [hx,map_zero]
  obtain ⟨F⟩ := label_filled hd hl x
  rw [smallWeight,internal_phase F x.property.1.choose_spec.legal,internal,static_surface β J K M x hx,
    dotProduct_zero,AddChar.map_zero_eq_one,mul_one,field_real]

theorem static_interaction (a x : SmallLabel N D L)
    (ha : smallWeight β J K 0 0 M a ≠ 0) (hx : smallWeight β J K 0 0 M x ≠ 0) :
    conj (pointKernel a x) = pointKernel a x := by
  unfold pointKernel pairFactor
  split
  · next hf =>
      rw [interaction,crossTerm,static_surface β J K M x hx,static_current β J K M a ha,
        dotProduct_zero,dotProduct_zero,zero_add,AddChar.map_zero_eq_one]
      split <;> simp
  · simp

theorem point_cluster_real (hd : 3 ≤ D) (hl : 16 ≤ L) :
    conj (clusterLog pointKernel (smallWeight (N := N) β J K 0 0 M)) =
      clusterLog pointKernel (smallWeight (N := N) β J K 0 0 M) :=
  Activity.cluster_real (small_real (N := N) β J K M hd hl) (static_interaction (N := N) β J K M)

end
end PolymerGas.Point
