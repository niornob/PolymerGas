import PolymerGas.Thermal.Dressing

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality
variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s)
    (R : X.Col p → X.Col (p+1+1) → Op N (X.cell (p+1)))
    (U V : Op N (X.cell (p+1)))

def RespectsSectors (X : Cellular (ZMod N)) (p : ℕ)
    (R : X.Col p → X.Col (p+1+1) → Op N (X.cell (p+1))) (V : Op N (X.cell (p+1))) :=
  ∀ a b, Commute ((R a b)ᴴ * V * R a b) (syndrome X p a b)

def UnitaryRepairs (X : Cellular (ZMod N)) (p : ℕ)
    (R : X.Col p → X.Col (p+1+1) → Op N (X.cell (p+1))) :=
  ∀ a b, (R a b)ᴴ * R a b = 1 ∧ R a b * (R a b)ᴴ = 1

theorem dress_smul (z : ℂ) : dress X p R (z • U) = z • dress X p R U := by
  simp only [dress,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

include P

theorem dress_adjoint (hu : RespectsSectors X p R U) :
    (dress X p R U)ᴴ = dress X p R Uᴴ := by
  simp only [dress,Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [(hu a b).eq,conjTranspose_mul,P.syndrome_adjoint,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc (R a b)ᴴ]

variable (hr : UnitaryRepairs X p R)
include hr

theorem dress_one : dress X p R 1 = 1 := by
  apply sector_ext P
  intro a b
  rw [dress_sector P,mul_one,(hr a b).1,one_mul]

theorem dress_mul (hv : RespectsSectors X p R V) :
    dress X p R U * dress X p R V = dress X p R (U * V) := by
  apply sector_ext P
  intro a b
  rw [Matrix.mul_assoc,dress_sector P R V,(hv a b).eq,← Matrix.mul_assoc,
    dress_sector P R U,dress_sector P R (U*V),Matrix.mul_assoc _ (syndrome X p a b),
    ← (hv a b).eq,← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (R a b),← Matrix.mul_assoc (R a b),
    (hr a b).2,one_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem dress_pow (hu : RespectsSectors X p R U) (n : ℕ) :
    dress X p R U ^ n = dress X p R (U^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,dress_one P R hr]
  | succ n ih => rw [pow_succ,ih,dress_mul P R _ _ hr hu,pow_succ]

theorem dress_isometry (hu : RespectsSectors X p R U) (hi : Uᴴ * U = 1) :
    (dress X p R U)ᴴ * dress X p R U = 1 := by
  rw [dress_adjoint P R U hu,dress_mul P R _ _ hr hu,hi,dress_one P R hr]

theorem dress_exchange (hu : RespectsSectors X p R U) (hv : RespectsSectors X p R V)
    (z : ℂ) (hm : U * V = z • (V * U)) :
    dress X p R U * dress X p R V = z • (dress X p R V * dress X p R U) := by
  rw [dress_mul P R _ _ hr hv,dress_mul P R _ _ hr hu,hm,dress_smul]

end
end PolymerGas.Thermal
