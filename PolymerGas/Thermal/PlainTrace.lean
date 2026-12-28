import PolymerGas.Thermal.FixedStep
import PolymerGas.Thermal.Compression
import PolymerGas.Thermal.TimedTail
import PolymerGas.Activity.Normalization
import PolymerGas.Activity.TorusCount

/-! Extract one spatial multiplicity per trace. The remaining local
normalization is a power of a single factor independent of the mesh size. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure Spacetime Cluster

variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

def realJ (i : (X).cell ((k:ℤ)+1)) := (u.J i).re
def realK (i : (X).cell ((k:ℤ)+1+1+1)) := (u.K i).re

def degeneracy (N D k : ℕ) : ℝ := (N:ℝ) ^ D.choose (k+2)

def localFactor : ℂ :=
  Complex.exp ((t:ℂ) * ((∑ a, realJ u a : ℝ) + (∑ c, realK u c : ℝ))) *
    (∏ b, zeroMode t (u.g b) * zeroMode t (u.f b))

variable (M : ℕ) [NeZero M]

def plainSteps := fun _ : ZMod M => ordinary (X) (k+1) u.J u.K u.g u.f t t

omit [NeZero M] in
theorem plain_regular : RegularGrid (plainSteps u t M) := by
  have hh := ordinary_good u t t
  constructor
  · rintro (⟨i,c⟩|⟨i,b⟩)
    · exact hh.1 c
    · exact hh.2.1 b
  · rintro (⟨i,b⟩|⟨i,a⟩)
    · exact hh.2.2.1 b
    · exact hh.2.2.2 a

omit [NeZero M] in
theorem plain_steps_eq : plainSteps u t M =
    steps (k := k) (fun _ => t) (fun _ => t) (realJ u) (realK u) u.f u.g := by
  funext i
  simp only [plainSteps,steps,realJ,realK,fun a => Complex.conj_eq_iff_re.mp (u.realJ a),
    fun a => Complex.conj_eq_iff_re.mp (u.realK a)]

theorem plain_factor :
    gridFactor (plainSteps u t M) = (degeneracy N D k : ℂ) * localFactor u t ^ M := by
  have ha := normalization (X) k M (M*t) (realJ u) (realK u) u.g u.f
  rw [torus_cohomology, repeated_step, Activity.factor, repeated_step] at ha
  rw [plain_steps_eq]
  refine ha.trans ?_
  unfold localFactor degeneracy
  rw [mul_pow,← Complex.exp_nat_mul,Finset.prod_pow]
  push_cast
  ring_nf

theorem plain_ratio :
    Matrix.trace (stepMatrix u t ^ M) / gridFactor (plainSteps u t M) =
      Gas.normalized (productDual (X) M) k 0 0
        (gridW (plainSteps u t M)) (gridV (plainSteps u t M)) := by
  rw [stepMatrix,sym_trace,trace_partition,Gas.normalized,map_zero]
  rfl

end
end PolymerGas.Thermal
