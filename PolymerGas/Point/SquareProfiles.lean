import PolymerGas.Point.Profile
import PolymerGas.Point.DoubleGrouped

/-! The normalized square trace is a sum over two center labels and an active edge set. -/

namespace PolymerGas.Point
open Quantum Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def profileEquiv (N D L : ℕ) : Profile N D L ≃
    (Vtx D L → ZMod N) × Finset (Link D L) × (Tile D L → ZMod N) where
  toFun z := (z.vertex,z.links,z.tile)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance profileFintype (N D L : ℕ) [NeZero N] [NeZero L] : Fintype (Profile N D L) :=
  Fintype.ofEquiv _ (profileEquiv N D L).symm

theorem sum_profiles (w : Profile N 2 L → ℂ) :
    (∑ z, w z) = ∑ l, ∑ E, ∑ m, w ⟨l,E,m⟩ := by
  rw [← (profileEquiv N 2 L).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

def squareWeight (z : Profile N 2 L) :=
  doubleGrouped (torus (ZMod N) 2 L) β J K g f z.vertex z.links z.tile M

def centers (z : Profile N 2 L) := (occupied z.vertex).card + (occupied z.tile).card

theorem profile_univ {I : Type} {a b : Fintype I} : @Finset.univ I a = @Finset.univ I b := by
  rw [Subsingleton.elim a b]

theorem square_trace :
    Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) / doubleFactor (torus (ZMod N) 2 L) β J K =
    ∑ z : Profile N 2 L, squareWeight β J K g f M z := by
  refine (double_grouped_trace (torus (ZMod N) 2 L) β J K g f M).trans ?_
  rw [sum_profiles]
  refine Finset.sum_congr ?_ fun l _ => Finset.sum_congr ?_ fun E _ =>
    Finset.sum_congr ?_ fun m _ => rfl
  all_goals exact profile_univ

theorem square_activity (z : Profile N 2 L) {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    ‖squareWeight β J K g f M z‖ ≤ ratio N β B ^ centers z *
      (Real.exp (β*s)-1)^z.links.card :=
  double_activity (torus (ZMod N) 2 L) β J K g f z.vertex z.links z.tile M
    hb hB hj hjb hk hkb hg hf hs

end
end PolymerGas.Point
