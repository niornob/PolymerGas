import PolymerGas.Cubical.BoxFilling
import PolymerGas.Cubical.Interval

/-! Local fillings in B × I and B × S¹ for independent spatial and time
periods. The degree of a product cycle at index p+1 is p+2. -/

namespace PolymerGas.Cubical
open Spacetime
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    {K : ∀ q : ℤ, X.cell q → Prop} {p : ℤ} {M : ℕ} [NeZero M]

def PositiveExact {R : Type} [CommRing R] (X : Cellular R)
    (K : ∀ q : ℤ, X.cell q → Prop) : Prop :=
  ∀ q, 0 < q+1 → LocalExact X q (K (q+1)) (K (q+1+1))

theorem strip_filling (h : PositiveExact X K) (I : Segment M) (hp : 0 < p+1+1)
    (z : Spacetime.Col X (p+1) M) (hz : (product X M).boundary p z = 0)
    (hs : Supported (strip X K (p+1) I) z) :
    ∃ y : Spacetime.Col X (p+1+1) M, Supported (strip X K (p+1+1) I) y ∧
      (product X M).boundary (p+1) y = z :=
  supported_filling (interval_exact X K p I (h (p+1) hp)) z hz hs

theorem circle_filling (h : PositiveExact X K) (hp : 1 < p+1+1)
    (z : Spacetime.Col X (p+1) M) (hz : (product X M).boundary p z = 0)
    (hs : Supported (whole X K (p+1) M) z) :
    ∃ y : Spacetime.Col X (p+1+1) M, Supported (whole X K (p+1+1) M) y ∧
      (product X M).boundary (p+1) y = z :=
  supported_filling (circle_exact X K p M (h (p+1) (by omega)) (h p (by omega))) z hz hs

variable {d L : ℕ} [NeZero L]

theorem box_positive (R : Type) [CommRing R] (B : Box d L) :
    PositiveExact (torus R d L) (InBox B) := box_exact R B

theorem box_strip (B : Box d L) (I : Segment M) (hp : 0 < p+1+1)
    (z : Spacetime.Col (torus (ZMod N) d L) (p+1) M)
    (hz : (product (torus (ZMod N) d L) M).boundary p z = 0)
    (hs : Supported (strip (torus (ZMod N) d L) (InBox B) (p+1) I) z) :
    ∃ y : Spacetime.Col (torus (ZMod N) d L) (p+1+1) M,
      Supported (strip (torus (ZMod N) d L) (InBox B) (p+1+1) I) y ∧
      (product (torus (ZMod N) d L) M).boundary (p+1) y = z :=
  strip_filling (box_positive _ B) I hp z hz hs

theorem box_circle (B : Box d L) (hp : 1 < p+1+1)
    (z : Spacetime.Col (torus (ZMod N) d L) (p+1) M)
    (hz : (product (torus (ZMod N) d L) M).boundary p z = 0)
    (hs : Supported (whole (torus (ZMod N) d L) (InBox B) (p+1) M) z) :
    ∃ y : Spacetime.Col (torus (ZMod N) d L) (p+1+1) M,
      Supported (whole (torus (ZMod N) d L) (InBox B) (p+1+1) M) y ∧
      (product (torus (ZMod N) d L) M).boundary (p+1) y = z :=
  circle_filling (box_positive _ B) hp z hz hs

end
end PolymerGas.Cubical
