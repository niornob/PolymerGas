import PolymerGas.Point.SquareLabels
import PolymerGas.Point.RootTotal

/-! Bound the total weight of polymers meeting a set of sites, then specialize to contact and volume bounds. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L] {w : SquareLabel N L → ℝ} {C : ℝ}

def SquareMass (w : SquareLabel N L → ℝ) (C : ℝ) :=
  (∀ x, 0 ≤ w x) ∧ ∀ (u : Finset (TorusSite 2 L)) (S : Finset (SquareLabel N L)),
    (∀ x ∈ S, ∃ i ∈ u, i ∈ footprint x.val) → (∑ x ∈ S, w x) ≤ u.card * C

omit [NeZero N] in
theorem square_mass_nonneg (h : SquareMass w C) : 0 ≤ C := by
  simpa using h.2 {.inl (origin 2 L)} ∅ (by simp)

theorem square_contact_mass (h : SquareMass w C) (a : SquareLabel N L) :
    (∑ x, ‖squareKernel a x‖ * w x) ≤
      (1+(squareDegree:ℝ)) * ((centers a.val:ℝ)+a.val.links.card) * C := by
  let S := Finset.univ.filter fun x : SquareLabel N L => ¬ SquareApart a.val x.val
  have he : (∑ x, ‖squareKernel a x‖ * w x) = ∑ x ∈ S, w x := by
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases ha : SquareApart a.val x.val <;> simp [squareKernel,ha]
  rw [he]
  refine (h.2 (squareVicinity a.val) S
    (fun _ hx => square_contact (Finset.mem_filter.mp hx).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast square_vicinity_card a.val)
    (square_mass_nonneg h)

theorem square_total_mass (h : SquareMass w C) :
    (∑ x, w x) ≤ (sitesPerCell 2:ℝ) * (L:ℝ)^2 * C := by
  have hu := h.2 Finset.univ Finset.univ (by
    intro x _
    obtain ⟨i,hi⟩ := x.property
    exact ⟨i,Finset.mem_univ _,hi.1⟩)
  rwa [Finset.card_univ,site_card,Nat.cast_mul,Nat.cast_pow] at hu

variable (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def squareActivity (x : SquareLabel N L) := squareWeight β J K g f M x.val

theorem square_mass {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    SquareMass (fun x => ‖squareActivity β J K g f M x‖ *
      Real.exp (2 * labelCost (gamma (ratio N β B)) x)) (
      uniformSum N 2 L (ratio N β B) (gamma (ratio N β B)) +
      squareSum N squareDegree (ratio N β B) (Real.exp (β*s)-1)) := by
  let W := squareRootWeight β J K g f M (gamma (ratio N β B))
  have hw (x : SquareLabel N L) : 0 ≤ W x.val :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  refine ⟨hw,?_⟩
  intro u S hu
  refine (cover_mass S (fun x => W x.val) (fun i x => i ∈ footprint x.val) u
    (fun x _ => hw x) hu).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  let T := S.filter fun x => i ∈ footprint x.val
  have ht (z) (hz : z ∈ T.image Subtype.val) : SquareAt i z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact square_reroot x (Finset.mem_filter.mp hx).2
  have hsum := square_root_sum β J K g f M _ ht hb hB hj hjb hk hkb hg hf hs h
  rw [Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)] at hsum
  refine le_trans (le_of_eq ?_) hsum
  unfold sliceMass
  exact Finset.sum_congr (by ext x; simp [T]) (fun _ _ => rfl)

end
end PolymerGas.Point
