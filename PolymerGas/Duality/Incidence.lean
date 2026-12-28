import PolymerGas.Duality.Time
import PolymerGas.Geometry.Product

/-! Entries of the product boundary, including the repeated endpoint at M = 1. -/

namespace PolymerGas.Duality
open Spacetime Matrix
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℕ) {M : ℕ} [NeZero M]
    (n i : ZMod M) (a : X.cell p) (b u : X.cell (p+1)) (c : X.cell (p+1+1))

private theorem entry (x : Cell X p M) (y : Cell X (p+1) M) :
    (product X M).bd p x y = D X p M (Pi.single x 1) y := rfl

theorem horizontal_entry :
    (product X M).bd p (.inl (n,b)) (.inl (i,c)) =
      if i = n then X.bd (p+1) b c else 0 := by
  rw [entry, D_horizontal, Cellular.d_apply]
  by_cases h : i = n <;> simp [Pi.single_apply, h]

theorem missing_entry :
    (product X M).bd p (.inr (n,a)) (.inl (i,c)) = 0 := by
  rw [entry, D_horizontal, Cellular.d_apply]
  simp

theorem vertical_entry :
    (product X M).bd p (.inr (n,a)) (.inr (i,u)) =
      if i = n then X.bd p a u else 0 := by
  rw [entry, D_vertical, Cellular.d_apply]
  by_cases h : i = n <;> simp [Pi.single_apply, h]

theorem time_entry :
    (product X M).bd p (.inl (n,b)) (.inr (i,u)) =
      if u = b then timeEndpointCoeff (p+1) i n else 0 := by
  rw [entry, D_vertical, Cellular.d_apply]
  rw [show ((p : ℤ)+1).natAbs = p+1 by omega]
  by_cases h : u = b <;> simp [Pi.single_apply, h, timeEndpointCoeff]

end
end PolymerGas.Duality
