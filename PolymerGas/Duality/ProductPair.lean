import PolymerGas.Duality.Grading
import PolymerGas.Geometry.SignedEntries

/-! Extend the spatial dual pairing through all adjacent product degrees.
Integer indices include the boundary below a degree-one dual cycle. -/
namespace PolymerGas.Duality
open Spacetime
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (d M : ℕ)

def productPair (p q : ℤ) (h : p+q+1 = d) :
    Cell X p M ≃ Cell (physical Y d) q M :=
  (Equiv.sumCongr
    (Equiv.prodCongr (slabTime d M) (matching Y d (p+1) q (by omega)))
    (Equiv.prodCongr (faceTime d M) (matching Y d p (q+1) (by omega)))).trans
      (Equiv.sumComm _ _)

theorem productPair_field (p s : ℕ) :
    productPair Y (p+1+(s+1)) M p (s+1) (by omega) = (ofDual Y p s).fieldPair M := by
  rfl

theorem productPair_flux (p s : ℕ) :
    productPair Y (p+1+(s+1)) M (p+1) s (by omega) = (ofDual Y p s).fluxPair M := by
  rfl

theorem signed_endpoint (p q : ℤ) (h : p+1+(q+1) = d) (i n : ZMod M) :
    timeEndpointCoeff (R := R) (p+1).natAbs i n =
      timeEndpointCoeff (q+1).natAbs (slabTime d M n) (faceTime d M i) := by
  have he := endpoint (R := R) (p+1).natAbs (q+1).natAbs i n
  have hp : ((p+1).natAbs + (q+1).natAbs) % 2 = d % 2 := by omega
  simpa only [slabTime,faceTime,hp] using he

variable [NeZero M]

theorem product_transpose (p q : ℤ) (h : p+1+(q+1) = d)
    (x : Cell X p M) (y : Cell X (p+1) M) :
    (product X M).bd p x y = (product (physical Y d) M).bd q
      (productPair Y d M (p+1) q (by omega) y) (productPair Y d M p (q+1) (by omega) x) := by
  let k := slabTime d M
  let f := faceTime d M
  let e := matching Y d p (q+1+1) (by omega)
  let g := matching Y d (p+1) (q+1) (by omega)
  let j := matching Y d (p+1+1) q (by omega)
  rcases x with ⟨n,b⟩ | ⟨n,a⟩ <;> rcases y with ⟨i,c⟩ | ⟨i,u⟩
  · change _ = (product (physical Y d) M).bd q (.inr (k i,j c)) (.inr (k n,g b))
    rw [bd_hh,bd_vv,show (physical Y d).bd q (j c) (g b) = X.bd (p+1) b c from
      physical_entry Y d (p+1) q (by omega) b c]
    simp only [k.injective.eq_iff,show n = i ↔ i = n from eq_comm]
  · change _ = (product (physical Y d) M).bd q (.inl (f i,g u)) (.inr (k n,g b))
    rw [bd_hv,bd_hv,signed_endpoint d M p q h]
    by_cases hbu : u = b
    · subst u
      rw [if_pos rfl,if_pos rfl]
    · rw [if_neg hbu,if_neg (show g b ≠ g u from fun he => hbu (g.injective he).symm)]
  · change _ = (product (physical Y d) M).bd q (.inr (k i,j c)) (.inl (f n,e a))
    rw [bd_vh,bd_vh]
  · change _ = (product (physical Y d) M).bd q (.inl (f i,g u)) (.inl (f n,e a))
    rw [bd_vv,bd_hh,show (physical Y d).bd (q+1) (g u) (e a) = X.bd p a u from
      physical_entry Y d p (q+1) (by omega) a u]
    simp only [f.injective.eq_iff,show n = i ↔ i = n from eq_comm]

end
end PolymerGas.Duality
