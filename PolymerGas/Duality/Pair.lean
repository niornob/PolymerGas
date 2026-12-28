import PolymerGas.Duality.Incidence

/-! The three relevant degrees of a spatial dual pair. Indices p and s are
one less than the primal and dual field degrees, respectively. -/

namespace PolymerGas.Duality
open Spacetime
open scoped Classical
noncomputable section

structure SpatialPair {R : Type} [CommRing R] (X Y : Cellular R) (p s : ℕ) where
  lower : X.cell p ≃ Y.cell (s+1+1)
  middle : X.cell (p+1) ≃ Y.cell (s+1)
  upper : X.cell (p+1+1) ≃ Y.cell s
  lower_inc : ∀ a b, X.bd p a b = Y.bd (s+1) (middle b) (lower a)
  upper_inc : ∀ b c, X.bd (p+1) b c = Y.bd s (upper c) (middle b)

namespace SpatialPair

variable {R : Type} [CommRing R] {X Y : Cellular R} {p s : ℕ}
    (P : SpatialPair X Y p s) (M : ℕ)

def fieldPair : Cell X p M ≃ Cell Y (s+1) M :=
  (Equiv.sumCongr (Equiv.prodCongr (slabTime (p+1+(s+1)) M) P.middle)
    (Equiv.prodCongr (faceTime (p+1+(s+1)) M) P.lower)).trans (Equiv.sumComm _ _)

def fluxPair : Cell X (p+1) M ≃ Cell Y s M :=
  (Equiv.sumCongr (Equiv.prodCongr (slabTime (p+1+(s+1)) M) P.upper)
    (Equiv.prodCongr (faceTime (p+1+(s+1)) M) P.middle)).trans (Equiv.sumComm _ _)

variable [NeZero M]

theorem product_incidence (x : Cell X p M) (y : Cell X (p+1) M) :
    (product X M).bd p x y = (product Y M).bd s (P.fluxPair M y) (P.fieldPair M x) := by
  let k := slabTime (p+1+(s+1)) M
  let f := faceTime (p+1+(s+1)) M
  rcases x with ⟨n,b⟩ | ⟨n,a⟩ <;> rcases y with ⟨i,c⟩ | ⟨i,u⟩
  · change _ = (product Y M).bd s (.inr (k i, P.upper c)) (.inr (k n, P.middle b))
    rw [horizontal_entry, vertical_entry, P.upper_inc]
    simp only [k.injective.eq_iff, show n = i ↔ i = n from eq_comm]
  · change _ = (product Y M).bd s (.inl (f i, P.middle u)) (.inr (k n, P.middle b))
    rw [time_entry, time_entry, endpoint (p+1) (s+1)]
    simp only [P.middle.injective.eq_iff, show b = u ↔ u = b from eq_comm]
    rfl
  · change _ = (product Y M).bd s (.inr (k i, P.upper c)) (.inl (f n, P.lower a))
    rw [missing_entry, missing_entry]
  · change _ = (product Y M).bd s (.inl (f i, P.middle u)) (.inl (f n, P.lower a))
    rw [vertical_entry, horizontal_entry, P.lower_inc]
    simp only [f.injective.eq_iff, show n = i ↔ i = n from eq_comm]

end SpatialPair
end
end PolymerGas.Duality
