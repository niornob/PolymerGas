import PolymerGas.Point.SmallData

/-! Stokes converts the two cross terms to pairings with the small polymer's own fillings. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

def internal (F : Fillings x) := magnetic x ⬝ᵥ F.surface

def crossTerm (a : TorusField N D L) (F : Fillings x) :=
  magnetic a ⬝ᵥ F.surface + F.primitive ⬝ᵥ current a

omit [NeZero N] in
theorem switch_filling (F : Fillings x) {B : Tile D L → ZMod N}
    (hb : (torus (ZMod N) D L).boundary (0+1) B = current a) :
    F.primitive ⬝ᵥ current a = magnetic x ⬝ᵥ B := by
  rw [← hb,← F.exactFlux]
  exact ((torus (ZMod N) D L).stokes (0+1) F.primitive B).symm

omit [NeZero N] in
theorem cross_symm (A : Fillings a) (F : Fillings x) :
    crossTerm a F = crossTerm x A := by
  rw [crossTerm,crossTerm,switch_filling F A.boundary,switch_filling A F.boundary,add_comm]

omit [NeZero N] in
theorem cross_split (F : Fillings x) {B : Tile D L → ZMod N}
    (hb : (torus (ZMod N) D L).boundary (0+1) B = current a) :
    (magnetic a + magnetic x) ⬝ᵥ (B + F.surface) =
      magnetic a ⬝ᵥ B + internal F + crossTerm a F := by
  rw [internal,crossTerm,switch_filling F hb,add_dotProduct,dotProduct_add,dotProduct_add]
  abel

theorem internal_phase (F : Fillings x) (h : Legal (torus (ZMod N) D L) x) :
    globalPhase (torus (ZMod N) D L) x = stdAddChar (internal F) :=
  fiber_filling _ 0 _ _ _ _ ⟨F.primitive,F.exactFlux⟩ (sub_eq_zero.mpr h.shift) _ F.boundary

def interaction (a : TorusField N D L) (F : Fillings x) : ℂ :=
  if (spatialGraph D L).Apart a x then stdAddChar (crossTerm a F) else 0

theorem interaction_norm (F : Fillings x) :
    ‖interaction a F‖ ≤ 1 := by
  unfold interaction
  split
  · exact (AddChar.norm_apply _ _).le
  · simp

theorem interaction_diff (F : Fillings x) : ‖interaction a F - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_one]; linarith [interaction_norm (a := a) F])

end
end PolymerGas.Point
