import PolymerGas.Point.ReadProfile
import PolymerGas.Point.ClassBound
import PolymerGas.Point.RootCount

/-! The profile estimate sums the absolute activities of every legal choice of the two edge powers. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem image_root_count (hd : (spatialGraph D L).DegreeLE Δ) (S : Finset (TorusField N D L))
    (hS : ∀ x ∈ S, RootedField r v k n x) :
    (S.image profileOf).card ≤ rootCount N Δ v k n := by
  refine point_root_count (r := r) hd _ ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact read_root (hS x hx)

theorem one_profile (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, RootedField r v k n x)
    (z : Profile N D L) (hz : z ∈ S.image profileOf)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s) :
    (∑ x ∈ S.filter fun x => profileOf x = z,
      ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖) ≤
    ratio N β B ^ v * ((Real.exp (β*s)-1) * (Real.exp (-β*A)^(2*(D-1)))⁻¹)^k *
      Real.exp (-β*A)^n := by
  have hp : RootProfile r v k n z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact read_root (hS x hx)
  let T := S.filter fun x => profileOf x = z
  have he (x) (hx : x ∈ T) := Finset.mem_filter.mp hx
  have hh := class_grouped (torus (ZMod N) D L) β J K g f z.vertex z.links z.tile M T
    (fun x hx => (hS x (he x hx).1).legal) (fun x hx => congrArg Profile.vertex (he x hx).2)
    (fun x hx => congrArg Profile.links (he x hx).2) (fun x hx => congrArg Profile.tile (he x hx).2)
  have hc := endpoint_activity (N := N) (D := D) (L := L) β J K g f z.vertex z.links z.tile M
    hb ha hB hj hjb hk hg hf hs hs₀
  rw [← hp.vertices,← hp.edges,← hp.faces]
  exact hh.trans (hc.1.trans hc.2)

theorem profile_mass (hd : (spatialGraph D L).DegreeLE Δ) (S : Finset (TorusField N D L))
    (hS : ∀ x ∈ S, RootedField r v k n x)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s) :
    (∑ x ∈ S, ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖) ≤
    (rootCount N Δ v k n : ℝ) *
      (ratio N β B ^ v * ((Real.exp (β*s)-1) * (Real.exp (-β*A)^(2*(D-1)))⁻¹)^k *
        Real.exp (-β*A)^n) := by
  have maps : ∀ x ∈ S, profileOf x ∈ S.image profileOf :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine (Finset.sum_le_sum (fun z hz =>
    one_profile β J K g f M S hS z hz hb ha hB hj hjb hk hg hf hs hs₀)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hq := (ratio_range (N := N) hb hB).1
  have hu := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb hs₀))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (image_root_count hd S hS)) (by positivity)

end
end PolymerGas.Point
