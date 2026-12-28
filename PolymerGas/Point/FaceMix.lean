import PolymerGas.Point.DoubleGrouped
import PolymerGas.Point.Exchange

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero M] (X : Cellular (ZMod N)) (x : Field X) (v w : FacePowers X M)

def faceRegion (X : Cellular (ZMod N)) (x : Field X) (c : X.cell ((0:ℤ)+1+1)) : Prop :=
  ∃ i, atFace X c i ∧ x i ≠ 0

def faceMix (X : Cellular (ZMod N)) (x : Field X) (v w : FacePowers X M) : FacePowers X M :=
  fun i c => if faceRegion X x c then v i c else w i c

omit [NeZero M] in
theorem face_mix_twice :
    faceMix X x (faceMix X x v w) (faceMix X x w v) = v := by
  funext i c
  by_cases h : faceRegion X x c <;> simp [faceMix, h]

theorem face_mix_charge (c : X.cell ((0:ℤ)+1+1)) :
    faceCharge X (faceMix X x v w) c =
      if faceRegion X x c then faceCharge X v c else faceCharge X w c := by
  classical
  by_cases h : faceRegion X x c
  · simp [faceMix, faceCharge, h, Finset.sum_apply]
  · simp [faceMix, faceCharge, h, Finset.sum_apply]

end
end PolymerGas.Point
