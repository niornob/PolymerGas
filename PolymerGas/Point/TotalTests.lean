import PolymerGas.Point.SmallExpansion
import PolymerGas.Point.Factorization
import PolymerGas.Cluster.Projection

/-! The two global tests are invariant under adding a field with local fillings. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

abbrev phase (a : TorusField N D L) := globalPhase (torus (ZMod N) D L) a

def BoundsBoth (a : TorusField N D L) :=
  magnetic a ∈ LinearMap.range ((torus (ZMod N) D L).d (0+1)) ∧
  current a ∈ LinearMap.range ((torus (ZMod N) D L).boundary (0+1))

omit [NeZero N] in
theorem current_add (a x : TorusField N D L) : current (a+x) = current a + current x := rfl

omit [NeZero N] in
theorem magnetic_add (a x : TorusField N D L) : magnetic (a+x) = magnetic a + magnetic x := rfl

omit [NeZero N] in
theorem bounds_add (a : TorusField N D L) (F : Fillings x) :
    BoundsBoth (a+x) ↔ BoundsBoth a := by
  have he : BoundsBoth x := ⟨⟨F.primitive,F.exactFlux⟩,⟨F.surface,F.boundary⟩⟩
  unfold BoundsBoth
  rw [current_add,magnetic_add]
  exact and_congr (Submodule.add_mem_iff_left _ he.1) (Submodule.add_mem_iff_left _ he.2)

theorem failed_tests (h : ¬ BoundsBoth a) : phase a = 0 := by
  by_cases hm : magnetic a ∈ LinearMap.range ((torus (ZMod N) D L).d (0+1))
  · exact fiber_vanish _ 0 _ _ _ _ (.inr (fun hc => h ⟨hm,hc⟩))
  · exact fiber_empty _ 0 _ _ _ _ hm

theorem phase_surface (ha : Legal (torus (ZMod N) D L) a)
    (hm : magnetic a ∈ LinearMap.range ((torus (ZMod N) D L).d (0+1)))
    {B : Tile D L → ZMod N} (hb : (torus (ZMod N) D L).boundary (0+1) B = current a) :
    phase a = stdAddChar (magnetic a ⬝ᵥ B) :=
  fiber_filling _ 0 _ _ _ _ hm (sub_eq_zero.mpr ha.shift) B hb

theorem total_phase_empty (N D L : ℕ) [NeZero N] [NeZero L] : phase (0 : TorusField N D L) = 1 := by
  rw [phase_surface (legal_zero _) ⟨0,map_zero _⟩ (B := 0) (map_zero _),dotProduct_zero,
    AddChar.map_zero_eq_one]

end
end PolymerGas.Point
