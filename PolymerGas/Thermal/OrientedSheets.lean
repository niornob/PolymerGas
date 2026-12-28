import PolymerGas.Cubical.Translates
import PolymerGas.Quantum.Logicals
import PolymerGas.Cubical.ShortPath

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Cubical Quantum
variable {D L p : ℕ} [NeZero L] (N : ℕ) [NeZero N]
    (S : Directions D ((p:ℤ)+1))
local notation "X" => torus (ZMod N) D L
local notation "Z" => dual (ZMod N) D L

def clockCycle (y : Vertex D L) : LinearMap.ker ((X).boundary p) :=
  ⟨sheet (ZMod N) S y,sheet_cycle (ZMod N) S y⟩

/-- Choose the orientation giving phase χ(1) in shift-clock order. -/
def shiftCycle (x : S.val → ZMod L) : LinearMap.ker ((Z).boundary ((p:ℤ)+1)) :=
  ⟨(-((-1 : ZMod N)^(p+1))) • dualSheet (ZMod N) S x,by
    rw [LinearMap.mem_ker,map_smul,dualSheet_cycle,smul_zero]⟩

theorem clockCycle_class (y z : Vertex D L) :
    ((X).presentation p).proj (clockCycle N S y) =
      ((X).presentation p).proj (clockCycle N S z) :=
  generator_translate N S y z

omit [NeZero N] in
theorem shiftCycle_class (x y : S.val → ZMod L) :
    (dualSpatial p (Z)).proj (shiftCycle N S x) =
      (dualSpatial p (Z)).proj (shiftCycle N S y) := by
  rw [← sub_eq_zero,← map_sub,Presentation.proj_zero_iff]
  obtain ⟨b,hb⟩ := dualSheet_filling (ZMod N) S x y
  refine ⟨(-((-1 : ZMod N)^(p+1))) • b,Subtype.ext ?_⟩
  change (Z).boundary p _ = (-((-1 : ZMod N)^(p+1))) • dualSheet (ZMod N) S x -
    (-((-1 : ZMod N)^(p+1))) • dualSheet (ZMod N) S y
  rw [map_smul,hb,smul_sub]

omit [NeZero N] in
theorem oriented_phase (x : S.val → ZMod L) (y : Vertex D L) :
    -((-1 : ZMod N)^(p+1) * (Z).intersection ((p:ℤ)+1)
      (shiftCycle N S x).val (clockCycle N S y).val) = 1 := by
  have hi := dual_intersection (ZMod N) S S x y
  rw [if_pos rfl] at hi
  unfold Dual.intersection at hi
  simp only [Dual.intersection,shiftCycle,clockCycle,map_smul,smul_dotProduct,
    smul_eq_mul,hi,mul_one,mul_neg,neg_neg,← mul_pow,one_pow]

end
end PolymerGas.Thermal
