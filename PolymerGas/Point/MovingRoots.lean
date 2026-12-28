import PolymerGas.Point.LatticeBounds
import PolymerGas.Point.SmallData

/-! Uniform estimates when the specified root is allowed to vary with the number of edges and faces. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {x : TorusField N D L}

def Pure (x : TorusField N D L) : Prop := linkCount x = 0 ∧ vertexCount x = 0

def RootEstimate (P : TorusField N D L → Prop) (w : TorusField N D L → ℝ) (K : ℝ) :=
  ∀ (R : ℕ → TorusSite D L) (S : Finset (TorusField N D L)),
    (∀ x ∈ S, AtRoot (R (extent x)) x) → (∀ x ∈ S, P x) → (∑ x ∈ S, w x) ≤ K

def MovingRoots (w : TorusField N D L → ℝ) (S₁ S₂ S₃ : ℝ) :=
  RootEstimate Pure w S₂ ∧ RootEstimate (fun x => ¬ Pure x) w (S₁+S₃)

variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem moving_roots
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    MovingRoots (rootWeight β J K g f M (gamma (ratio N β B)))
      (uniformSum N D L (ratio N β B) (gamma (ratio N β B)))
      (faceSum N (spatialDegree D) D (Real.exp (-β*A)))
      (edgeSum N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) := by
  have hd := torus_degree D L
  have hx := static_bounds h.ratio.1 h.ratio.2 h.static.1 h.static.2
  have ht := eta_power h.ratio.1 h.ratio.2 h.degree
  constructor
  · intro R S hr hp
    exact varying_face_roots β J K g f M R hd S hr (fun x h => (hp x h).1)
      (fun x h => (hp x h).2) _ hb ha hB hj hjb hk hg hf hs hx.2.1
  · intro R S hr hp
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => linkCount x = 0)]
    apply add_le_add
    · have he : ∀ x ∈ S.filter (fun x => linkCount x = 0), linkCount x = 0 :=
        fun _ h => (Finset.mem_filter.mp h).2
      have hv : ∀ x ∈ S.filter (fun x => linkCount x = 0), vertexCount x ≠ 0 :=
        fun x h hx => hp x (Finset.mem_filter.mp h).1 ⟨he x h,hx⟩
      refine uniform_roots β J K g f M _ (r := R 0) ?_ he hv _ hb ha hB hj hjb hk hg hf hs
      intro x hx
      have h₁ := hr x (Finset.mem_filter.mp hx).1
      have h₂ := (uniform_counts h₁ (he x hx) (hv x hx)).2
      rwa [extent,he x hx,h₂,Nat.zero_add] at h₁
    · exact varying_active_roots β J K g f M R hd _ (fun x h => hr x (Finset.mem_filter.mp h).1)
        (fun _ hx => Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2) _ ht.1 ht.2 hb ha hB hj hjb hk
        hg hf hs hs₀ (vertex_decay h.ratio.1 h.ratio.2).2 (source_bounds h).1 hx.1

end
end PolymerGas.Point
