import PolymerGas.Thermal.SheetOwner

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

/-- A two-to-one cyclic quotient at both time scales. -/
structure TimeCover (b B a : ℕ) where
  twice : B = 2*b
  coarse : ZMod B →+* ZMod b
  fine : ZMod (B*a) →+* ZMod (b*a)

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}

def TimeCover.ofDouble (h : B = 2*b) : TimeCover b B a where
  twice := h
  coarse := ZMod.castHom (show b ∣ B by rw [h]; exact dvd_mul_left _ _) _
  fine := ZMod.castHom (show b*a ∣ B*a by rw [h,mul_assoc]; exact dvd_mul_left _ _) _

def TimeCover.cellMap (C : TimeCover b B a) :
    Spacetime.Cell X p (B*a) → Spacetime.Cell X p (b*a)
  | .inl (i,x) => .inl (C.fine i,x)
  | .inr (i,x) => .inr (C.fine i,x)

def timeBlock {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m) (d : Bool) :
    Spacetime.Cell X p M → ZMod m
  | .inl (i,_) => T.owner i
  | .inr (i,_) => T.owner (slabIndex d i)

def InBand {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m) (d : Bool)
    (r : ℕ) (c : ZMod m) (x : Spacetime.Col X p M) :=
  ∀ i, x i ≠ 0 → Span r c (timeBlock T d i)

theorem time_address {M m D L : ℕ} [NeZero M] [NeZero m] (G : Grid X D L)
    (T : TimeBlocks M m) (d : Bool) (i : Spacetime.Cell X p M) :
    timeBlock T d i = block (G.address T d i) := by cases i <;> rfl

theorem block_map (C : TimeCover b B a) (d : Bool) (i : Spacetime.Cell X p (B*a)) :
    C.coarse (timeBlock (equalBlocks B a) d i) =
      timeBlock (equalBlocks b a) d (C.cellMap i) := by
  rcases i with ⟨i,x⟩|⟨i,x⟩
  · exact project_owner C.twice C.coarse C.fine i
  · exact project_aligned_owner C.twice C.coarse C.fine d i

theorem InBand.widen {M m : ℕ} [NeZero M] [NeZero m] {T : TimeBlocks M m}
    {x : Spacetime.Col X p M} {v u : ZMod m} {s : ℕ}
    (hx : InBand T d r v x) (hv : Span s u v) : InBand T d (s+r) u x :=
  fun i hi => hv.trans (hx i hi)

end
end PolymerGas.Thermal
