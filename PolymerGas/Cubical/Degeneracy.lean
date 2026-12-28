import PolymerGas.Cubical.Code
import PolymerGas.Cubical.Labels
import PolymerGas.Cubical.Homology
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The simultaneous +1 eigenspace of the checks has one complex
amplitude per coordinate label. No primality or large-volume assumption. -/

namespace PolymerGas.Cubical
open Quantum
open scoped Classical
noncomputable section

variable (N d L p : ℕ) [NeZero N] [NeZero L]

abbrev Labels (N d p : ℕ) := Directions d ((p : ℤ)+1) → ZMod N

def encode (f : Labels N d p → ℂ) : State (torus (ZMod N) d L) p :=
  fun s => if (torus (ZMod N) d L).d (p+1) s = 0 then f (readout s) else 0

theorem encode_mem (f : Labels N d p → ℂ) :
    encode N d L p f ∈ code (torus (ZMod N) d L) p := by
  apply (code_iff (dual (ZMod N) d L) p _).mpr
  constructor
  · intro s hs
    simp [encode, hs]
  · intro s g
    simp only [encode, map_add, Cellular.d_d, add_zero, readout_add]

def codeEquiv : (Labels N d p → ℂ) ≃ₗ[ℂ] code (torus (ZMod N) d L) p where
  toFun f := ⟨encode N d L p f, encode_mem N d L p f⟩
  invFun v k := v.val (representative L k)
  left_inv f := by
    funext k
    change encode N d L p f (representative L k) = f k
    rw [encode, if_pos (representative_closed L k), readout_representative]
  right_inv v := by
    apply Subtype.ext
    funext s
    obtain ⟨hz,hg⟩ := (code_iff (dual (ZMod N) d L) p _).mp v.property
    change (if (torus (ZMod N) d L).d (p+1) s = 0 then
      v.val (representative L (readout s)) else 0) = v.val s
    split
    · next hs =>
      obtain ⟨g,he⟩ := flat_rep s hs
      exact (hg _ g).symm.trans (congrArg v.val he.symm)
    · next hs => exact (hz _ hs).symm
  map_add' f g := by
    apply Subtype.ext
    funext s
    change encode N d L p (f+g) s = encode N d L p f s + encode N d L p g s
    unfold encode
    split <;> simp
  map_smul' a f := by
    apply Subtype.ext
    funext s
    change encode N d L p (a • f) s = a • encode N d L p f s
    unfold encode
    split <;> simp

theorem code_dimension :
    Module.finrank ℂ (code (torus (ZMod N) d L) p) = N ^ d.choose (p+1) := by
  rw [← (codeEquiv N d L p).finrank_eq, Module.finrank_fintype_fun_eq_card]
  unfold Labels
  rw [Fintype.card_fun, ZMod.card, direction_count d (p+1) _ (by omega)]

end
end PolymerGas.Cubical
