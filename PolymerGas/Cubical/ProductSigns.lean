import PolymerGas.Cubical.DualBox
import PolymerGas.Cubical.SharpProduct

/-! Removing the spatial orientation signs commutes with the chain
boundary and preserves the number of nonzero labels. -/
namespace PolymerGas.Cubical
noncomputable section

variable {N d L M : ℕ} [NeZero L] [NeZero M] (p : ℤ)
local notation "R" => ZMod N
local notation "X" => torus R d L
local notation "Y" => dualGrid R d L

def removeSigns (N d L : ℕ) [NeZero L] (p : ℤ) :
    (dualGrid (ZMod N) d L).Col p ≃ₗ[ZMod N] (torus (ZMod N) d L).Col p where
  toFun := unsign _ p
  invFun := resign _ p
  left_inv z := by
    funext a
    change orientation (ZMod N) a.val.2 * (orientation (ZMod N) a.val.2 * z a) = z a
    rw [← mul_assoc,orientation_square,one_mul]
  right_inv := unsign_resign _ p
  map_add' x y := by funext a; exact mul_add _ _ _
  map_smul' r x := by funext a; exact mul_left_comm _ _ _

theorem signs_boundary (z : (Y).Col (p+1)) :
    (X).boundary p (removeSigns N d L (p+1) z) = removeSigns N d L p ((Y).boundary p z) := by
  funext a
  change _ = orientation R a.val.2 * ((Y).boundary p z) (gridCell R d L p a)
  rw [Cellular.boundary_apply,Cellular.boundary_apply,Finset.mul_sum]
  apply Fintype.sum_equiv (gridCell R d L (p+1))
  intro b
  rw [grid_entry]
  change entry R a.val b.val * (orientation R b.val.2 * _) =
    orientation R a.val.2 * (dualEntry R a.val b.val * _)
  unfold dualEntry
  conv_rhs =>
    rw [← mul_assoc,← mul_assoc,← mul_assoc,orientation_square,one_mul]
  ring

theorem signs_mass (z : (Y).Col p) : mass (removeSigns N d L p z) = mass z := by
  unfold mass
  apply Fintype.sum_equiv (gridCell R d L p)
  intro a
  have he : removeSigns N d L p z a = 0 ↔ z (gridCell R d L p a) = 0 := by
    change orientation R a.val.2 * z (gridCell R d L p a) = 0 ↔ _
    constructor
    · intro h
      have hh := congrArg (fun t => orientation R a.val.2 * t) h
      simpa only [← mul_assoc,orientation_square,one_mul,mul_zero] using hh
    · intro h; rw [h,mul_zero]
  simp only [ne_eq,he]

open Spacetime

def timeSigns (N d L M : ℕ) [NeZero L] (p : ℤ) :
    Col (dualGrid (ZMod N) d L) p M ≃ₗ[ZMod N] Col (torus (ZMod N) d L) p M where
  toFun z := levels _ p (fun i => removeSigns N d L (p+1) (hor _ p z i))
    (fun i => removeSigns N d L p (vert _ p z i))
  invFun z := levels _ p (fun i => (removeSigns N d L (p+1)).symm (hor _ p z i))
    (fun i => (removeSigns N d L p).symm (vert _ p z i))
  left_inv z := by
    apply col_ext
    · intro i; exact (removeSigns N d L (p+1)).symm_apply_apply (hor _ p z i)
    · intro i; exact (removeSigns N d L p).symm_apply_apply (vert _ p z i)
  right_inv z := by
    apply col_ext
    · intro i; exact (removeSigns N d L (p+1)).apply_symm_apply (hor _ p z i)
    · intro i; exact (removeSigns N d L p).apply_symm_apply (vert _ p z i)
  map_add' x y := by
    apply col_ext
    · intro i; exact (removeSigns N d L (p+1)).map_add (hor _ p x i) (hor _ p y i)
    · intro i; exact (removeSigns N d L p).map_add (vert _ p x i) (vert _ p y i)
  map_smul' r x := by
    apply col_ext
    · intro i; exact (removeSigns N d L (p+1)).map_smul r (hor _ p x i)
    · intro i; exact (removeSigns N d L p).map_smul r (vert _ p x i)


theorem timeSigns_boundary (z : Col Y (p+1) M) :
    (Spacetime.product X M).boundary p (timeSigns N d L M (p+1) z) =
      timeSigns N d L M p ((Spacetime.product Y M).boundary p z) := by
  apply col_ext X p M
  · intro i
    rw [boundary_hor]
    change (X).boundary (p+1) (removeSigns N d L (p+1+1) (hor Y (p+1) z i)) +
        (-1 : R)^(p+1).natAbs • (removeSigns N d L (p+1) (vert Y (p+1) z (i-1)) -
          removeSigns N d L (p+1) (vert Y (p+1) z i)) =
      removeSigns N d L (p+1) (hor Y p ((Spacetime.product Y M).boundary p z) i)
    rw [boundary_hor,signs_boundary,map_add,map_smul,map_sub]
  · intro i
    rw [boundary_vert]
    change (X).boundary p (removeSigns N d L (p+1) (vert Y (p+1) z i)) =
      removeSigns N d L p (vert Y p ((Spacetime.product Y M).boundary p z) i)
    rw [boundary_vert,signs_boundary]

theorem timeSigns_mass (z : Col Y p M) : mass (timeSigns N d L M p z) = mass z := by
  rw [mass_split X, mass_split Y]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => signs_mass (p+1) (hor Y p z i))
    (Finset.sum_congr rfl fun i _ => signs_mass p (vert Y p z i))

end
end PolymerGas.Cubical
