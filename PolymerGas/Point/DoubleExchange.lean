import PolymerGas.Point.DriftSwap
import PolymerGas.Point.Match

/-! The exchange uses a fixed region of the first profile in both directions. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero M] (X : Cellular (ZMod N)) (x y : Field X)

abbrev DoubleHistory (M : ℕ) := (ZMod M → Layer X) × FacePowers X M

def doubleMix (a b : DoubleHistory X M) : DoubleHistory X M :=
  (mix X x a.1 b.1,faceMix X x a.2 b.2)

omit [NeZero M] in
theorem double_mix_twice (a b : DoubleHistory X M) :
    doubleMix X x (doubleMix X x a b) (doubleMix X x b a) = a :=
  Prod.ext (mix_twice X x a.1 b.1) (face_mix_twice X x a.2 b.2)

def doubleExchange (M : ℕ) : Equiv.Perm (DoubleHistory X M × DoubleHistory X M) :=
  Function.Involutive.toPerm
    (fun p => (doubleMix X x p.1 p.2,doubleMix X x p.2 p.1))
    (fun p => Prod.ext (double_mix_twice X x p.1 p.2) (double_mix_twice X x p.2 p.1))

def DoubleFits (a : DoubleHistory X M) := Fits X x a.1 ∧ faceCharge X a.2 = flux X x

theorem double_mix_fits {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    (a b : DoubleHistory X M) :
    DoubleFits X x a ∧ DoubleFits X y b ↔
      DoubleFits X (x+y) (doubleMix X x a b) ∧ DoubleFits X 0 (doubleMix X x b a) := by
  simp only [DoubleFits,doubleMix]
  rw [and_and_and_comm, fits_mix X x y a.1 b.1 hG ha, face_pair_mix X x y a.2 b.2 hG ha,
    and_and_and_comm]

end
end PolymerGas.Point
