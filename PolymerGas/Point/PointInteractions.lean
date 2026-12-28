import PolymerGas.Point.InteractionSum

/-! The explicit three-sum bound for the actual contact and linking factor. Only the second argument needs a small filling. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

def pairFactor (a x : TorusField N D L) : ℂ :=
  if h : Nonempty (Fillings x) then interaction a (Classical.choice h) else 0

theorem pair_filled (a : TorusField N D L) (hx : Nonempty (Fillings x)) :
    ∃ F : Fillings x, pairFactor a x = interaction a F :=
  ⟨Classical.choice hx,dif_pos hx⟩

variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def doubleWeight (γ : ℝ) (x : TorusField N D L) :=
  ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖ * Real.exp (2 * fieldCost γ x)

theorem weight_locations (γ : ℝ) :
    rootWeight β J K g f M γ =
      fun x => doubleWeight β J K g f M γ x * locationFactor D (extent x) := by
  funext x
  simp only [rootWeight,rootFactor,doubleWeight,fieldCost,locationFactor,extent,
    Nat.cast_add,add_assoc,mul_assoc]

theorem point_interactions
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    (hL : 16 ≤ L) (ha' : ∃ r, AtRoot r a) (S : Finset (TorusField N D L))
    (hr : ∀ x ∈ S, ∃ r, AtRoot r x) (hl : ∀ x ∈ S, ¬ Large x) :
    (∑ x ∈ S, ‖pairFactor a x - 1‖ * doubleWeight β J K g f M (gamma (ratio N β B)) x) ≤
      interactionCost (spatialDegree D) D * influence a
      (uniformSum N D L (ratio N β B) (gamma (ratio N β B)))
      (faceSum N (spatialDegree D) D (Real.exp (-β*A)))
      (edgeSum N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) := by
  have hh := moving_roots β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h
  rw [weight_locations] at hh
  refine interaction_sum hh ha' S (fun x _ => ?_) hr (pairFactor a) (fun x hx => ?_)
  · unfold doubleWeight
    positivity
  · exact pair_filled a (small_fillings h.dimension hL (hr x hx).choose_spec.legal (hl x hx))

end
end PolymerGas.Point
