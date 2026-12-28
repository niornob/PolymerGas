import PolymerGas.Cubical.Contraction
import PolymerGas.Cubical.Decompose
import PolymerGas.Cubical.Supported

/-! Local Poincaré lemma and fillings on the original periodic complex.
The potential only has to agree on the box. The filling itself is zero outside. -/

namespace PolymerGas.Cubical
noncomputable section

variable {d L : ℕ} [NeZero L] {R : Type} [CommRing R] {p : ℤ}

theorem extend_closed_on (B : Box d L) (w : Cell d L p → R)
    (hw : ∀ a, InBox B (p+1) a → (torus R d L).d p w a = 0)
    (c : Cube d L) (hc : Inside B c) : diff (extend w) c = 0 :=
  extend_closed_at w c fun h => hw ⟨c,h⟩ hc

theorem box_exact (R : Type) [CommRing R] (B : Box d L) (p : ℤ) (hp : 0 < p+1) :
    LocalExact (torus R d L) p (InBox B (p+1)) (InBox B (p+1+1)) := by
  intro w hw
  obtain ⟨g, k, hg⟩ := box_contraction B (extend w) (extend_closed_on B w hw)
  refine ⟨fun a => g a.val, ?_⟩
  intro c hc
  have he := hg c.val hc
  have hn : c.val.2.card ≠ 0 := by have := c.property; omega
  rw [extend_cell, if_neg hn, add_zero] at he
  exact (torus_d R p g c).trans he.symm

theorem box_filling {N : ℕ} [NeZero N] (B : Box d L) (hp : 0 < p+1)
    (z : Cell d L (p+1) → ZMod N) (hz : (torus (ZMod N) d L).boundary p z = 0)
    (hs : Supported (InBox B (p+1)) z) :
    ∃ y : Cell d L (p+1+1) → ZMod N, Supported (InBox B (p+1+1)) y ∧
      (torus (ZMod N) d L).boundary (p+1) y = z :=
  supported_filling (box_exact _ B p hp) z hz hs

end
end PolymerGas.Cubical
