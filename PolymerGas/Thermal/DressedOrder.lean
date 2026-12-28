import PolymerGas.Thermal.DressedWeyl

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Z" => dual (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)
local notation "R" => sectorRepair (N := N) h t hL
local notation "W" => dress (X) (k+1) (R)
local notation "C" => LinearMap.ker (Cellular.boundary (X) ((k+1:ℕ):ℤ))
local notation "F" => LinearMap.ker (Dual.boundary (Z) (((k+1:ℕ):ℤ)+1))

theorem dressed_wilson_laws (ν : C) :
    let U := (W) (wilson (X) (k+1) ν.val)
    Uᴴ * U = 1 ∧ U ^ N = 1 := by
  have hr := sector_unitary (N := N) h t hL
  have hu := wilson_respects h t hL ν
  dsimp only
  refine ⟨dress_isometry (P) (R) _ hr hu ?_,?_⟩
  · rw [wilson,clock_adjoint,← clock_add,neg_add_cancel,clock_zero]
  · rw [dress_pow (P) (R) _ hr hu,wilson,clock_period,dress_one (P) (R) hr]

theorem dressed_thooft_laws (μ : F) :
    let U := (W) (thooft (k+1) (Z) μ.val)
    Uᴴ * U = 1 ∧ U ^ N = 1 := by
  have hr := sector_unitary (N := N) h t hL
  have hu := thooft_respects h t hL μ
  dsimp only
  refine ⟨dress_isometry (P) (R) _ hr hu ?_,?_⟩
  · rw [thooft,shift_adjoint,← shift_add,neg_add_cancel,shift_zero]
  · rw [dress_pow (P) (R) _ hr hu,thooft,shift_period,dress_one (P) (R) hr]

theorem dressed_wilson_commute (ν ν' : C) :
    Commute ((W) (wilson (X) (k+1) ν.val)) ((W) (wilson (X) (k+1) ν'.val)) := by
  have hr := sector_unitary (N := N) h t hL
  change _ * _ = _ * _
  rw [dress_mul (P) (R) _ _ hr (wilson_respects h t hL ν'),
    dress_mul (P) (R) _ _ hr (wilson_respects h t hL ν)]
  unfold wilson
  rw [← clock_add,← clock_add,add_comm ν.val]

theorem dressed_thooft_commute (μ μ' : F) :
    Commute ((W) (thooft (k+1) (Z) μ.val)) ((W) (thooft (k+1) (Z) μ'.val)) := by
  have hr := sector_unitary (N := N) h t hL
  change _ * _ = _ * _
  rw [dress_mul (P) (R) _ _ hr (thooft_respects h t hL μ'),
    dress_mul (P) (R) _ _ hr (thooft_respects h t hL μ)]
  unfold thooft
  rw [← shift_add,← shift_add,add_comm (_ • _)]

end
end PolymerGas.Thermal
