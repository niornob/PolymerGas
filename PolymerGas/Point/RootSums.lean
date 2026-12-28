import PolymerGas.Point.Radius

/-! The three disjoint rooted contributions under the explicit point-charge temperature and source bounds. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

structure RootSums (r : TorusSite D L) (w : TorusField N D L → ℝ)
    (S₁ S₂ S₃ : ℝ) : Prop where
  uniform : ∀ S : Finset (TorusField N D L), (∀ x ∈ S, AtRoot r x) →
    (∀ x ∈ S, linkCount x = 0) → (∀ x ∈ S, vertexCount x ≠ 0) → (∑ x ∈ S, w x) ≤ S₁
  pure : ∀ S : Finset (TorusField N D L), (∀ x ∈ S, AtRoot r x) →
    (∀ x ∈ S, linkCount x = 0) → (∀ x ∈ S, vertexCount x = 0) → (∑ x ∈ S, w x) ≤ S₂
  active : ∀ S : Finset (TorusField N D L), (∀ x ∈ S, AtRoot r x) →
    (∀ x ∈ S, 1 ≤ linkCount x) → (∑ x ∈ S, w x) ≤ S₃

theorem point_roots (hd : (spatialGraph D L).DegreeLE Δ)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N Δ D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) (r : TorusSite D L) :
    RootSums r (rootWeight β J K g f M (gamma (ratio N β B)))
      (uniformSum N D L (ratio N β B) (gamma (ratio N β B)))
      (faceSum N Δ D (Real.exp (-β*A)))
      (edgeSum N Δ D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) := by
  have hx := static_bounds h.ratio.1 h.ratio.2 h.static.1 h.static.2
  have ht := eta_power h.ratio.1 h.ratio.2 h.degree
  constructor
  · intro S hS he hv
    exact uniform_roots β J K g f M S hS he hv _ hb ha hB hj hjb hk hg hf hs
  · intro S hS he hv
    exact face_roots β J K g f M hd S hS he hv _ hb ha hB hj hjb hk hg hf hs hx.2.1
  · intro S hS he
    exact active_roots β J K g f M hd S hS he _ ht.1 ht.2 hb ha hB hj hjb hk hg hf hs hs₀
      (vertex_decay h.ratio.1 h.ratio.2).2 (source_bounds h).1 hx.1

omit [NeZero N] in
theorem nonuniform_roots {w : TorusField N D L → ℝ} {a b c : ℝ} (h : RootSums r w a b c)
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, AtRoot r x)
    (hp : ∀ x ∈ S, 0 < linkCount x + tileCount x) : (∑ x ∈ S, w x) ≤ b+c := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => linkCount x = 0)]
  refine add_le_add (h.pure _ (fun x hx => hS x (Finset.mem_filter.mp hx).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2) ?_)
    (h.active _ (fun x hx => hS x (Finset.mem_filter.mp hx).1)
      (fun _ hx => Nat.pos_of_ne_zero (Finset.mem_filter.mp hx).2))
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  by_contra hv
  have hh := hp x hx
  rw [he,(uniform_counts (hS x hx) he hv).2] at hh
  exact (Nat.lt_irrefl 0) hh

end
end PolymerGas.Point
