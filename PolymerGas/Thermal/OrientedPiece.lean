import PolymerGas.Thermal.SpatialWinding

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L k : ℕ} [NeZero L]
    {p : ℤ}
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

local notation "e" => gridCell (ZMod N) D L (p+1)

theorem signs_support (x : (Y).Col (p+1)) (i : (X).cell (p+1)) :
    removeSigns N D L (p+1) x i ≠ 0 ↔ x (e i) ≠ 0 := by
  change orientation (ZMod N) i.val.2 * x (e i) ≠ 0 ↔ _
  constructor
  · intro h he
    exact h (by rw [he,mul_zero])
  · intro h he
    have he' := congrArg (fun r => orientation (ZMod N) i.val.2 * r) he
    simp only [← mul_assoc,orientation_square,one_mul,mul_zero] at he'
    exact h he'

theorem signs_reach (x : (Y).Col (p+1)) (i j : (X).cell (p+1)) :
    ((G).touch (p+1)).Reach (removeSigns N D L (p+1) x) i j ↔
      ((H).touch (p+1)).Reach x (e i) (e j) := by
  constructor
  · exact reach_map (e) (fun a b h =>
      ⟨(signs_support x a).mp h.1,(signs_support x b).mp h.2.1,h.2.2⟩)
  · intro h
    have ha (a : (Y).cell (p+1)) (hh : x a ≠ 0) :
        removeSigns N D L (p+1) x ((e).symm a) ≠ 0 :=
      (signs_support x _).mpr (by rwa [Equiv.apply_symm_apply])
    exact reach_map (y := removeSigns N D L (p+1) x) (e).symm
      (fun a b hab => ⟨ha a hab.1,ha b hab.2.1,hab.2.2⟩) h

theorem signs_piece (x : (Y).Col (p+1)) (i : (X).cell (p+1)) :
    removeSigns N D L (p+1) (((H).touch (p+1)).piece x (e i)) =
      ((G).touch (p+1)).piece (removeSigns N D L (p+1) x) i := by
  funext j
  change orientation (ZMod N) j.val.2 * ((H).touch (p+1)).piece x (e i) (e j) = _
  rw [Contact.piece,Contact.piece,signs_reach]
  split
  · rfl
  · exact mul_zero _

theorem winding_oriented (x : (Y).Col (p+1))
    (hx : Winds (X) p ((G).touch (p+1)) (removeSigns N D L (p+1) x)) :
    Winds (Y) p ((H).touch (p+1)) x := by
  obtain ⟨i,hi,hc,hn⟩ := hx
  rw [← signs_piece,signs_boundary] at hc
  rw [← signs_piece] at hn
  refine ⟨e i,(signs_support x i).mp hi,?_,?_⟩
  · exact (removeSigns N D L p).injective (hc.trans (map_zero _).symm)
  · rintro ⟨f,hf⟩
    exact hn ⟨_,(signs_boundary (p+1) f).trans (congrArg _ hf)⟩

end
end PolymerGas.Thermal
