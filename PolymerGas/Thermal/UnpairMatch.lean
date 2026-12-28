import PolymerGas.Thermal.MatchBand

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Duality

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {p q : ℤ} {c : ZMod B} {C : TimeCover b B a}

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "V" => dual (ZMod N) D L

variable (h : p+q+1 = D) {M : ℕ} [NeZero M]

omit [NeZero N] [NeZero b] [NeZero B] [NeZero a] in
theorem aligned_map (C : TimeCover b B a) (i : Spacetime.Cell (X) p (B*a)) :
    C.cellMap (alignedCell (V) D (B*a) p q h i) =
      alignedCell (V) D (b*a) p q h (C.cellMap i) := by
  rcases i with ⟨i,x⟩|⟨i,x⟩
  · change Sum.inr (C.fine (i + -1),_) = Sum.inr (C.fine i + -1,_)
    simp
  · rfl

omit [NeZero N] in
theorem unpair_support (y : Spacetime.Col (Y) q M) (i : Spacetime.Cell (X) p M) :
    unpair h y i ≠ 0 ↔ y (alignedCell (V) D M p q h i) ≠ 0 := by
  have he := (aligned_ne (V) D M p q h (unpair h y) i).symm
  simpa only [unpair,LinearEquiv.apply_symm_apply] using he

omit [NeZero N] in
theorem unpair_value (C : TimeCover b B a)
    (z : Spacetime.Col (Y) q (B*a)) (w : Spacetime.Col (Y) q (b*a))
    (i : Spacetime.Cell (X) p (B*a))
    (he : w (alignedCell (V) D (b*a) p q h (C.cellMap i)) =
      z (alignedCell (V) D (B*a) p q h i)) :
    unpair h w (C.cellMap i) = unpair h z i := by
  rcases i with ⟨i,x⟩|⟨i,x⟩
  · have hz := aligned_vertical (V) D (B*a) p q h (unpair h z) i x
    have hw := aligned_vertical (V) D (b*a) p q h (unpair h w) (C.fine i) x
    simp only [unpair,LinearEquiv.apply_symm_apply,sub_eq_add_neg] at hz hw
    have e := hw.symm.trans (he.trans hz)
    split at e <;> simpa [TimeCover.cellMap,unpair] using e
  · have hz := aligned_horizontal (V) D (B*a) p q h (unpair h z) i x
    have hw := aligned_horizontal (V) D (b*a) p q h (unpair h w) (C.fine i) x
    simp only [unpair,LinearEquiv.apply_symm_apply] at hz hw
    exact hw.symm.trans (he.trans hz)

omit [NeZero N] in
theorem unpair_match {z : Spacetime.Col (Y) q (B*a)} {w : Spacetime.Col (Y) q (b*a)}
    (hz : ChainMatch C true r c z w) :
    ChainMatch C false r c (unpair h z) (unpair h w) := by
  constructor
  · intro i hi
    have ht := hz.band _ ((unpair_support h z i).mp hi)
    rw [time_address (orientedGrid (ZMod N) D L),← (crossing _ h i).1,← time_address] at ht
    exact ht
  · intro i hi
    apply unpair_value h
    rw [← aligned_map]
    exact hz.value _ ((unpair_support h z i).mp hi)
  · intro j hj
    obtain ⟨v,hv,he⟩ := hz.onto _ ((unpair_support h w j).mp hj)
    obtain ⟨i,rfl⟩ := (alignedCell (V) D (B*a) p q h).surjective v
    rw [aligned_map] at he
    exact ⟨i,(unpair_support h z i).mpr hv,(alignedCell (V) D (b*a) p q h).injective he⟩

end
end PolymerGas.Thermal
