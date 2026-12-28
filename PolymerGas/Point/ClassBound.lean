import PolymerGas.Point.Factorization

/-! A fixed-label class of marked components costs no extra factor for the two aggregate powers. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (σ : X.Col ((0:ℤ)+1+1))

theorem class_grouped (M : ℕ) [NeZero M] (S : Finset (Field X))
    (hS : ∀ x ∈ S, Legal X x)
    (hl : ∀ x ∈ S, labels X x = l) (he : ∀ x ∈ S, edgesOf X x = E)
    (hσ : ∀ x ∈ S, flux X x = σ) :
    (∑ x ∈ S, ‖fieldWeight X β J K g f M x‖) ≤ ∑ p, ‖grouped X β J K g f l E σ M p‖ := by
  have hi : Set.InjOn (powersOf X) S := by
    intro x hx y hy hp
    have eq : readField X x = readField X y := by
      rw [readField,readField,hl _ hx,hl _ hy,he _ hx,he _ hy,hσ _ hx,hσ _ hy,hp]
    exact congrArg (fun z : {z : Field X // Legal X z} => z.val)
      (read_injective X (a₁ := ⟨x,hS _ hx⟩) (a₂ := ⟨y,hS _ hy⟩) eq)
  calc
    _ = ∑ p ∈ S.image (powersOf X), ‖grouped X β J K g f l E σ M p‖ := by
      rw [Finset.sum_image hi]
      exact Finset.sum_congr rfl fun x hx => by rw [fieldWeight,hl x hx,he x hx,hσ x hx]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)

theorem class_bound (M : ℕ) [NeZero M] (S : Finset (Field X))
    (hS : ∀ x ∈ S, Legal X x)
    (hl : ∀ x ∈ S, labels X x = l) (he : ∀ x ∈ S, edgesOf X x = E)
    (hσ : ∀ x ∈ S, flux X x = σ)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    {C : ℕ} (hc : ∀ b, (Finset.univ.filter fun c => X.bd ((0:ℤ)+1) b c ≠ 0).card ≤ C) :
    (∑ x ∈ S, ‖fieldWeight X β J K g f M x‖) ≤
      ratio N β B ^ (occupied l).card * (Real.exp (β*s) - 1) ^ E.card *
        Real.exp (-β*A) ^ ((occupied σ).card - C * E.card) :=
  (class_grouped X β J K g f l E σ M S hS hl he hσ).trans
    (support_bound X β J K g f l E σ M hb ha hB hj hjb hk hg hf hs hc)

end
end PolymerGas.Point
