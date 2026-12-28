import PolymerGas.Point.SwapPhase

/-! Two separated fields cannot affect the same face, even through two different incident edges. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (x y : Field X)
    (u v : ZMod M → Layer X)

omit [NeZero N] in
theorem swap_face {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    (hu : Fits X x u) (hv : Fits X y v) (c : X.cell ((0:ℤ)+1+1)) (β K : ℝ) :
    faceWeight β K (flux X x c) (fun i => drift X u i c) *
      faceWeight β K (flux X y c) (fun i => drift X v i c) =
    faceWeight β K (flux X (x+y) c) (fun i => drift X (mix X x u v) i c) *
      faceWeight β K (flux X 0 c) (fun i => drift X (mix X x v u) i c) := by
  by_cases hx : ∀ i, atFace X c i → x i = 0
  · have he (b) (h : X.bd ((0:ℤ)+1) b c ≠ 0) : ¬ x (.inr (.inl b)) ≠ 0 :=
      not_not.mpr (hx _ h)
    have h₁ := drift_local X (mix X x u v) v c (fun b h => by rw [mix_edges,if_neg (he b h)])
    have h₂ := drift_local X (mix X x v u) u c (fun b h => by rw [mix_edges,if_neg (he b h)])
    simp only [flux,Pi.add_apply,Pi.zero_apply,hx (.inr (.inr c)) rfl,zero_add,h₁,h₂,mul_comm]
  · push Not at hx
    obtain ⟨i,hi,hx⟩ := hx
    have hy (j) (hj : atFace X c j) : y j = 0 :=
      by_contra fun hn => ha _ _ hx hn (hG.face c _ _ hi hj)
    have h₁ : ∀ b, X.bd ((0:ℤ)+1) b c ≠ 0 → edgeAt X (mix X x u v) b = edgeAt X u b := by
      intro b h
      rw [mix_edges]
      split
      · rfl
      · next hn => rw [empty_of_zero X x u hu (not_not.mp hn),empty_of_zero X y v hv (hy _ h)]
    have h₂ : ∀ b, X.bd ((0:ℤ)+1) b c ≠ 0 → edgeAt X (mix X x v u) b = edgeAt X v b := by
      intro b h
      rw [mix_edges]
      split
      · rfl
      · next hn => rw [empty_of_zero X x u hu (not_not.mp hn),empty_of_zero X y v hv (hy _ h)]
    simp only [flux,Pi.add_apply,Pi.zero_apply,hy (.inr (.inr c)) rfl,add_zero,
      drift_local X _ _ c h₁,drift_local X _ _ c h₂]

end
end PolymerGas.Point
