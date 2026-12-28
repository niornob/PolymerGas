import PolymerGas.Cubical.Supported
import PolymerGas.Geometry.Product

/-! Local exactness on a product with the whole time circle. Solve
on each horizontal slice, then solve the remaining vertical cochain. -/

namespace PolymerGas.Cubical
open Spacetime
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R)
    (K : ∀ q : ℤ, X.cell q → Prop) (p : ℤ) {M : ℕ}

def cylinder (V E : ZMod M → Prop) : Spacetime.Cell X p M → Prop
  | .inl (i,b) => V i ∧ K (p+1) b
  | .inr (i,a) => E i ∧ K p a

def whole (M : ℕ) : Spacetime.Cell X p M → Prop :=
  cylinder X K p (fun _ => True) (fun _ => True)

def levels (h : ZMod M → X.Col (p+1)) (v : ZMod M → X.Col p) : Spacetime.Col X p M :=
  Spacetime.assemble X p M (h, v)

def hor (w : Spacetime.Col X p M) (i : ZMod M) : X.Col (p+1) :=
  fun b => w (.inl (i,b))

def vert (w : Spacetime.Col X p M) (i : ZMod M) : X.Col p :=
  fun a => w (.inr (i,a))

theorem time_parity (R : Type) [CommRing R] (p : ℤ) :
    (-1 : R)^(p+1+1).natAbs = -((-1 : R)^(p+1).natAbs) := by
  rcases (show (p+1+1).natAbs = (p+1).natAbs + 1 ∨
      (p+1).natAbs = (p+1+1).natAbs + 1 by omega) with h | h
  · rw [h, pow_succ, mul_neg_one]
  · rw [h, pow_succ, mul_neg_one, neg_neg]

theorem closed_slab (w : Spacetime.Col X (p+1) M) (i : ZMod M) (b : X.cell (p+1+1))
    (hw : D X (p+1) M w (.inr (i,b)) = 0) :
    X.d (p+1) (vert X (p+1) w i) b =
      (-1 : R)^(p+1).natAbs * (hor X (p+1) w (i+1) b - hor X (p+1) w i b) := by
  rw [D_vertical, time_parity R p, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hw
  exact hw

theorem circle_exact (M : ℕ) [NeZero M]
    (ha : LocalExact X (p+1) (K (p+1+1)) (K (p+1+1+1)))
    (hb : LocalExact X p (K (p+1)) (K (p+1+1))) :
    LocalExact (product X M) p (whole X K (p+1) M) (whole X K (p+1+1) M) := by
  intro w hw
  have hc (i : ZMod M) : ∀ c, K (p+1+1+1) c → X.d (p+1+1) (hor X (p+1) w i) c = 0 := by
    intro c h
    have e := hw (.inl (i,c)) ⟨trivial,h⟩
    rw [product_d, D_horizontal] at e
    exact e
  choose h hh using fun i => ha (hor X (p+1) w i) (hc i)
  let e := (-1 : R)^(p+1).natAbs
  let r (i : ZMod M) := vert X (p+1) w i - e • (h (i+1) - h i)
  have hr (i : ZMod M) : ∀ b, K (p+1+1) b → X.d (p+1) (r i) b = 0 := by
    intro b hK
    have ht := hw (.inr (i,b)) ⟨trivial,hK⟩
    rw [product_d] at ht
    unfold r
    rw [map_sub, map_smul, map_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
      hh (i+1) b hK, hh i b hK, closed_slab X p w i b ht, smul_eq_mul, sub_self]
  choose g hg using fun i => hb (r i) (hr i)
  refine ⟨levels X p h g, ?_⟩
  rintro (⟨i,b⟩ | ⟨i,a⟩) ⟨_,hK⟩
  · rw [product_d, D_horizontal]
    exact hh i b hK
  · rw [product_d, D_vertical]
    change X.d p (g i) a + e * (h (i+1) a - h i a) = vert X (p+1) w i a
    rw [hg i a hK]
    exact sub_add_cancel _ _

end
end PolymerGas.Cubical
