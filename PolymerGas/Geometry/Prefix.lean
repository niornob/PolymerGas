import PolymerGas.Cubical.Arc

/-! Inclusive sums on the cyclic index. The jump of the primitive
is concentrated on slice zero, even when the period equals one. -/
namespace PolymerGas.Spacetime
open Cubical

variable {M : ℕ} [NeZero M] {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

def partialSum (f : ZMod M → A) (i : ZMod M) := arc f i + f i

theorem partial_step (f : ZMod M → A) (i : ZMod M) :
    partialSum f i - partialSum f (i-1) = f i - (if i = 0 then ∑ n, f n else 0) := by
  have he := arc_step f (i-1)
  have hi : i-1 = -1 ↔ i = 0 := by
    rw [sub_eq_iff_eq_add,neg_add_cancel]
  simp only [sub_add_cancel,hi] at he
  unfold partialSum
  rw [show arc f i = f (i-1) - (if i = 0 then ∑ n, f n else 0) + arc f (i-1)
    from sub_eq_iff_eq_add.mp he]
  abel

theorem partial_back (v : ZMod M → A) (i : ZMod M) :
    partialSum (fun n => v n - v (n-1)) i = v i - v (-1) := by
  have he := arc_diff (fun n => v (n-1)) i
  simp only [add_sub_cancel_right,zero_sub] at he
  rw [partialSum,he]
  abel

omit [NeZero M] in
theorem partial_map [Module R A] [Module R B] (F : A →ₗ[R] B)
    (f : ZMod M → A) (i : ZMod M) :
    F (partialSum f i) = partialSum (fun n => F (f n)) i := by
  rw [partialSum,partialSum,arc,arc,map_add,map_sum]

omit [NeZero M] in
theorem partial_smul [Module R A] (r : R) (f : ZMod M → A) (i : ZMod M) :
    partialSum (fun n => r • f n) i = r • partialSum f i := by
  simp only [partialSum,arc,smul_add,Finset.smul_sum]

end PolymerGas.Spacetime
