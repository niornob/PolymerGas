import PolymerGas.Point.FamilyTrace
import PolymerGas.Point.Ordering

/-! Exchange two independent histories. Transfer the stars at both ends of each selected edge together. -/

namespace PolymerGas.Point
open Gas Function
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (x y : Field X)
    (u v : ZMod M → Layer X)

def starRegion (a : X.cell 0) : Prop :=
  x (.inl a) ≠ 0 ∨ ∃ b, X.bd 0 a b ≠ 0 ∧ x (.inr (.inl b)) ≠ 0

def mix := (histories X M).symm
  (fun a => if starRegion X x a then starAt X u a else starAt X v a,
   fun b => if x (.inr (.inl b)) ≠ 0 then edgeAt X u b else edgeAt X v b)

omit [NeZero N] [NeZero M] in
theorem mix_stars (a : X.cell 0) :
    starAt X (mix X x u v) a = if starRegion X x a then starAt X u a else starAt X v a := rfl

omit [NeZero N] [NeZero M] in
theorem mix_edges (b : X.cell ((0:ℤ)+1)) :
    edgeAt X (mix X x u v) b =
      if x (.inr (.inl b)) ≠ 0 then edgeAt X u b else edgeAt X v b := by
  exact congrFun (congrArg Prod.snd ((histories X M).apply_symm_apply
    (fun a => if starRegion X x a then starAt X u a else starAt X v a,
     fun e => if x (.inr (.inl e)) ≠ 0 then edgeAt X u e else edgeAt X v e))) b

omit [NeZero N] [NeZero M] in
theorem mix_twice : mix X x (mix X x u v) (mix X x v u) = u := by
  apply (histories X M).injective
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · change starAt X (mix X x (mix X x u v) (mix X x v u)) a = starAt X u a
    simp only [mix_stars]
    split <;> rfl
  · change edgeAt X (mix X x (mix X x u v) (mix X x v u)) b = edgeAt X u b
    simp only [mix_edges]
    split <;> rfl

def exchange (M : ℕ) : ((ZMod M → Layer X) × (ZMod M → Layer X)) ≃
    ((ZMod M → Layer X) × (ZMod M → Layer X)) :=
  Involutive.toPerm (fun p => (mix X x p.1 p.2, mix X x p.2 p.1))
    (fun p => Prod.ext (mix_twice X x p.1 p.2) (mix_twice X x p.2 p.1))

omit [NeZero N] in
theorem region_clear {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    {a : X.cell 0} (hr : starRegion X x a) : y (.inl a) = 0 := by
  by_contra hn
  rcases hr with h | ⟨b,hb,hx⟩
  · exact ha _ _ h hn (G.self _)
  · exact ha _ _ hx hn (hG.shift b _ _ rfl hb)

end
end PolymerGas.Point
