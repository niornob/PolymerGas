import PolymerGas.Geometry.Product

namespace PolymerGas.Spacetime
open Matrix
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) {M : ℕ} [NeZero M]
    (n i : ZMod M) (a : X.cell p) (b u : X.cell (p+1)) (c : X.cell (p+1+1))

private theorem entry (x : Cell X p M) (y : Cell X (p+1) M) :
    (product X M).bd p x y = D X p M (Pi.single x 1) y := rfl

theorem bd_hh :
    (product X M).bd p (.inl (n,b)) (.inl (i,c)) =
      if i = n then X.bd (p+1) b c else 0 := by
  rw [entry, D_horizontal, Cellular.d_apply]
  by_cases h : i = n <;> simp [Pi.single_apply, h]

theorem bd_vh :
    (product X M).bd p (.inr (n,a)) (.inl (i,c)) = 0 := by
  rw [entry, D_horizontal, Cellular.d_apply]
  simp

theorem bd_vv :
    (product X M).bd p (.inr (n,a)) (.inr (i,u)) =
      if i = n then X.bd p a u else 0 := by
  rw [entry, D_vertical, Cellular.d_apply]
  by_cases h : i = n <;> simp [Pi.single_apply, h]

theorem bd_hv :
    (product X M).bd p (.inl (n,b)) (.inr (i,u)) =
      if u = b then timeEndpointCoeff (p+1).natAbs i n else 0 := by
  rw [entry, D_vertical, Cellular.d_apply]
  by_cases h : u = b <;> simp [Pi.single_apply, h, timeEndpointCoeff]

end
end PolymerGas.Spacetime