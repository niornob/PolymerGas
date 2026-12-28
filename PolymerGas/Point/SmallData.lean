import PolymerGas.Point.SharedBox
import PolymerGas.Point.RootTotal

/-! The size cutoff for both fillings ignores charged vertices, even when they connect distant pieces. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {x : TorusField N D L}

def current (x : TorusField N D L) : Link D L → ZMod N :=
  (powersOf (torus (ZMod N) D L) x).2

def magnetic (x : TorusField N D L) : Tile D L → ZMod N :=
  flux (torus (ZMod N) D L) x

def extent (x : TorusField N D L) := linkCount x + tileCount x

omit [NeZero N] in
theorem current_active {b : Link D L} (h : current x b ≠ 0) : x (.inr (.inl b)) ≠ 0 :=
  fun e => h (congrArg (fun m : Mark N => m.2.2) e)

omit [NeZero N] in
theorem magnetic_active {c : Tile D L} (h : magnetic x c ≠ 0) : x (.inr (.inr c)) ≠ 0 :=
  fun e => h (congrArg (fun m : Mark N => m.2.1) e)

omit [NeZero N] in
theorem current_size (x : TorusField N D L) : (sites (current x)).card ≤ linkCount x := by
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, current_active ((mem_sites b).mp hb)⟩

omit [NeZero N] in
theorem magnetic_size (x : TorusField N D L) : (sites (magnetic x)).card = tileCount x := by
  unfold tileCount
  congr 1
  ext c
  simp only [mem_sites,occupied,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

structure Fillings (x : TorusField N D L) where
  surface : Tile D L → ZMod N
  primitive : Link D L → ZMod N
  boundary : (torus (ZMod N) D L).boundary (0+1) surface = current x
  exactFlux : (torus (ZMod N) D L).d (0+1) primitive = magnetic x
  atFace : ∀ c, surface c ≠ 0 → ∃ b, current x b ≠ 0 ∧ SharedBox (extent x) b.val c.val
  atEdge : ∀ b, primitive b ≠ 0 → ∃ c, magnetic x c ≠ 0 ∧
    SharedBox (extent x) (partner c.val) (partner b.val)

theorem small_fillings (hd : 3 ≤ D) (hl : 16 ≤ L)
    (hx : Legal (torus (ZMod N) D L) x) (hs : ¬ Large x) : Nonempty (Fillings x) := by
  have hL : 2*extent x+2 < L := by unfold extent; unfold Large at hs; omega
  obtain ⟨F,hF,hface⟩ := surface_boxes hL (current x) hx.boundary
    ((current_size x).trans (Nat.le_add_right _ _))
  obtain ⟨w,hw,hedge⟩ := primitive_boxes hd hL (magnetic x) hx.closed
    ((magnetic_size x).trans_le (Nat.le_add_left _ _))
  exact ⟨⟨F,w,hF,hw,hface,hedge⟩⟩

end
end PolymerGas.Point
