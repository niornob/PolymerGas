import PolymerGas.Cubical.TimeFilling
import PolymerGas.Duality.Grading

/-! Transport local exactness to the reoriented dual grid in its
physical grading. The underlying coordinate support stays unchanged. -/

namespace PolymerGas.Cubical
noncomputable section

variable {d L : ℕ} [NeZero L] (R : Type) [CommRing R]

abbrev dualGrid (d L : ℕ) [NeZero L] := Duality.physical (dual R d L) d

def gridCell (d L : ℕ) [NeZero L] (p : ℤ) :
    Cell d L p ≃ (dualGrid R d L).cell p where
  toFun c := ⟨c.val, by rw [c.property]; omega⟩
  invFun c := ⟨c.val, by rw [c.property]; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cast_grid {p q : ℤ} (h : p = q) (c : (dual R d L).cell p) :
    (cast (congrArg (dual R d L).cell h) c).val = c.val := by
  subst q
  rfl

theorem grid_entry (p : ℤ) (a : Cell d L p) (b : Cell d L (p+1)) :
    (dualGrid R d L).bd p (gridCell R d L p a) (gridCell R d L (p+1) b) =
      dualEntry R a.val b.val := by
  change dualEntry R (cast (congrArg (dual R d L).cell
    (show (d : ℤ)-p = d-(p+1)+1 by omega)) (gridCell R d L p a)).val b.val = _
  rw [cast_grid R (show (d : ℤ)-p = d-(p+1)+1 by omega)]
  rfl

def dualRegion (B : Box d L) (p : ℤ) (c : (dualGrid R d L).cell p) : Prop :=
  Inside B c.val

def unsign (p : ℤ) (w : (dualGrid R d L).Col p) : (torus R d L).Col p :=
  fun a => orientation R a.val.2 * w (gridCell R d L p a)

def resign (p : ℤ) (h : (torus R d L).Col p) : (dualGrid R d L).Col p :=
  fun a => orientation R a.val.2 * h ((gridCell R d L p).symm a)

theorem unsign_resign (p : ℤ) (h : (torus R d L).Col p) :
    unsign R p (resign R p h) = h := by
  funext a
  change orientation R a.val.2 * (orientation R a.val.2 * h a) = h a
  rw [← mul_assoc, orientation_square, one_mul]

theorem unsign_d (p : ℤ) (w : (dualGrid R d L).Col p) (b : Cell d L (p+1)) :
    (torus R d L).d p (unsign R p w) b =
      orientation R b.val.2 * (dualGrid R d L).d p w (gridCell R d L (p+1) b) := by
  rw [Cellular.d_apply, Cellular.d_apply, Finset.mul_sum]
  apply Fintype.sum_equiv (gridCell R d L p)
  intro a
  rw [grid_entry]
  change entry R a.val b.val * (orientation R a.val.2 * _) =
    orientation R b.val.2 * (dualEntry R a.val b.val * _)
  unfold dualEntry
  generalize orientation R a.val.2 = u
  generalize entry R a.val b.val = t
  conv_rhs =>
    rw [← mul_assoc, ← mul_assoc, mul_left_comm (orientation R b.val.2) u,
      orientation_square, mul_one]
  ring

theorem dual_positive (B : Box d L) :
    PositiveExact (dualGrid R d L) (dualRegion R B) := by
  intro p hp w hw
  have he (c : Cell d L (p+1+1)) (hc : InBox B _ c) :
      (torus R d L).d (p+1) (unsign R (p+1) w) c = 0 := by
    rw [unsign_d, hw (gridCell R d L _ c) hc, mul_zero]
  obtain ⟨h,hh⟩ := box_exact R B p hp _ he
  refine ⟨resign R p h, ?_⟩
  intro b hb
  obtain ⟨a,rfl⟩ := (gridCell R d L (p+1)).surjective b
  have eq := unsign_d R p (resign R p h) a
  rw [unsign_resign, hh a hb] at eq
  have e := congrArg (fun t => orientation R a.val.2 * t) eq
  simp only [unsign, ← mul_assoc, orientation_square, one_mul] at e
  exact e.symm

theorem dual_box_filling {N : ℕ} [NeZero N] (B : Box d L) {p : ℤ} (hp : 0 < p+1)
    (z : (dualGrid (ZMod N) d L).Col (p+1))
    (hz : (dualGrid (ZMod N) d L).boundary p z = 0)
    (hs : Supported (dualRegion (ZMod N) B (p+1)) z) :
    ∃ y : (dualGrid (ZMod N) d L).Col (p+1+1),
      Supported (dualRegion (ZMod N) B (p+1+1)) y ∧
      (dualGrid (ZMod N) d L).boundary (p+1) y = z :=
  supported_filling (dual_positive _ B p hp) z hz hs

end
end PolymerGas.Cubical
