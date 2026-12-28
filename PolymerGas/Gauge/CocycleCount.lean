import PolymerGas.Gauge.Extension
import PolymerGas.Duality.Fourier

/-! Counting open cocycles without choosing representatives or a splitting. -/
namespace PolymerGas.Gauge
open Duality
open scoped Classical
noncomputable section

theorem codomain_count {R A M : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (V : Submodule R M) (f : A →ₗ[R] M)
    (h : ∀ a, f a ∈ V) :
    Nat.card V = Nat.card (LinearMap.range f) *
      Nat.card (V ⧸ LinearMap.range (f.codRestrict V h)) := by
  have he : Nat.card (LinearMap.range (f.codRestrict V h)) = Nat.card (LinearMap.range f) := by
    rw [← Nat.card_congr (LinearMap.quotKerEquivRange (f.codRestrict V h)).toEquiv,
      LinearMap.ker_codRestrict, Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv]
  rw [← he]
  exact Submodule.card_eq_card_quotient_mul_card _

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

theorem cocycle_count :
    Nat.card (flat X p y) =
      Nat.card (LinearMap.range (X.d p)) * Nat.card (skeleton X p y).H := by
  have h := (kernel_image (restrictD X p y)).symm.trans (kernel_image (X.boundary p))
  rw [image_card _ _ (open_stokes X p y), ← image_card _ _ (X.stokes p)] at h
  have hz : Nat.card (LinearMap.ker (X.boundary p)) =
      Nat.card (LinearMap.range (openBoundary X p y)) * Nat.card (skeleton X p y).H :=
    codomain_count _ _ (open_square X p y)
  rw [hz] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (LinearMap.range (openBoundary X p y))
    from Nat.card_pos)
  exact h.trans (by rw [mul_comm _ (Nat.card (LinearMap.range (X.d p))),
    mul_assoc, mul_comm (Nat.card (LinearMap.range (openBoundary X p y)))])

def coSkeleton : Presentation (ZMod N) where
  Fill := X.Col p
  Cycle := flat X p y
  bd := (X.d p).codRestrict _ fun ψ => (flat_iff X p y _).mpr fun c _ => by
    rw [X.d_d]; rfl

omit [NeZero N] in
theorem coboundary_count :
    Nat.card (flat X p y) =
      Nat.card (LinearMap.range (X.d p)) * Nat.card (coSkeleton X p y).H :=
  codomain_count (flat X p y) (X.d p) (fun ψ => (flat_iff X p y _).mpr fun c _ => by
    rw [X.d_d]; rfl)

theorem equal_order : Nat.card (coSkeleton X p y).H = Nat.card (skeleton X p y).H := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (LinearMap.range (X.d p)) from Nat.card_pos)
  rw [← coboundary_count, ← cocycle_count]

end
end PolymerGas.Gauge
