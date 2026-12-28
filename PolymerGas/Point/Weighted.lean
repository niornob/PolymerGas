import PolymerGas.Point.Tilted
import PolymerGas.Point.ProfileMass

/-! The weighted bound at a fixed root and fixed counts has three geometric rates. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def vertexCount (x : TorusField N D L) := (occupied (profileOf x).vertex).card
def linkCount (x : TorusField N D L) := (profileOf x).links.card
def tileCount (x : TorusField N D L) := (occupied (profileOf x).tile).card

def rootWeight (γ : ℝ) (x : TorusField N D L) :=
  ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖ *
    rootFactor D γ (vertexCount x) (linkCount x) (tileCount x)

def edgePenalty (D : ℕ) (u x : ℝ) := u * (x^(2*(D-1)))⁻¹

theorem weight_fixed (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, RootedField r v k n x)
    (γ : ℝ) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) =
    (∑ x ∈ S, ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖) * rootFactor D γ v k n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [rootWeight,vertexCount,linkCount,tileCount,(hS x hx).vertices,(hS x hx).edges,(hS x hx).faces]

theorem weighted_profile (hd : (spatialGraph D L).DegreeLE Δ) (S : Finset (TorusField N D L))
    (hS : ∀ x ∈ S, RootedField r v k n x) (γ : ℝ) {η T : ℝ} (he : 0 < η) (ht : (1+η)^Δ = T)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) ≤
      2 * N * (1+η) * vertexRate (ratio N β B) γ T ^ v *
        edgeRate N Δ D T η (edgePenalty D (Real.exp (β*s)-1) (Real.exp (-β*A))) ^ k *
        faceRate N Δ D T (Real.exp (-β*A)) ^ n := by
  rw [weight_fixed β J K g f M S hS]
  have hu := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb hs₀))
  refine (mul_le_mul_of_nonneg_right
    (profile_mass β J K g f M hd S hS hb ha hB hj hjb hk hg hf hs hs₀)
    (show 0 ≤ rootFactor D γ v k n by unfold rootFactor; positivity)).trans ?_
  exact tilted_cost N D v k n γ he ht (ratio_range hb hB).1 (by positivity) (Real.exp_pos _).le

end
end PolymerGas.Point
