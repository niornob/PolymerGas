import PolymerGas.Point.SquareGradient
import PolymerGas.Point.SquareProfiles

/-! Both center species propagate across inactive edges. Without active edges each species is constant. -/

namespace PolymerGas.Point
open Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def Propagates (z : Profile N 2 L) :=
  ∀ b : Link 2 L, b ∉ z.links →
    (torus (ZMod N) 2 L).d 0 z.vertex b = 0 ∧
    (torus (ZMod N) 2 L).boundary (0+1) z.tile b = 0

theorem square_propagates (z : Profile N 2 L) (h : squareWeight β J K g f M z ≠ 0) :
    Propagates z :=
  inactive_gradients (torus (ZMod N) 2 L) β J K g f z.vertex z.links z.tile M h

omit [NeZero N] in
theorem square_endpoints {z : Profile N 2 L} (h : Propagates z)
    (b : Link 2 L) (a w : Vtx 2 L) (ha : IsFace a.val b.val) (hw : IsFace w.val b.val) :
    (b ∉ z.links → z.vertex a = z.vertex w) ∧
    (dualLink N L b ∉ z.links → z.tile (dualCenter N L a) = z.tile (dualCenter N L w)) :=
  ⟨fun hb => equal_endpoints z.vertex b (h b hb).1 a w ha hw,
    fun hb => dual_endpoints z.tile b (h _ hb).2 a w ha hw⟩

omit [NeZero N] in
theorem square_flat (l : Vtx 2 L → ZMod N)
    (h : ∀ b, (torus (ZMod N) 2 L).d 0 l b = 0) : ∃ t, ∀ a, l a = t := by
  let B : Box 2 L := fun _ => ⟨0,L-1,by have := NeZero.pos L; omega⟩
  obtain ⟨a,ha⟩ := box_constant B l (fun c _ => h c)
  refine ⟨a,fun b => ha b ?_⟩
  intro i
  have hb : b.val.2 = ∅ := Finset.card_eq_zero.mp (by have := b.property; omega)
  rw [hb,if_neg (Finset.notMem_empty _)]
  change (b.val.1 i - 0).val ≤ L - 1
  have := ZMod.val_lt (b.val.1 i - 0)
  omega

omit [NeZero N] in
theorem square_static {z : Profile N 2 L} (h : Propagates z) (he : z.links = ∅) :
    (∃ t, ∀ a, z.vertex a = t) ∧ (∃ t, ∀ c, z.tile c = t) := by
  have hu (b) := h b (by rw [he]; exact Finset.notMem_empty _)
  refine ⟨square_flat _ (fun b => (hu b).1),?_⟩
  have hh : ∀ b, (torus (ZMod N) 2 L).d 0 (z.tile ∘ dualCenter N L) b = 0 := by
    intro b
    rw [dual_gradient,(hu _).2,mul_zero]
  obtain ⟨t,ht⟩ := square_flat _ hh
  refine ⟨t,fun c => ?_⟩
  obtain ⟨a,rfl⟩ := (dualCenter N L).surjective c
  exact ht a

end
end PolymerGas.Point
