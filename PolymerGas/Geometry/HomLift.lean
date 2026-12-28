import PolymerGas.Geometry.Homology

namespace PolymerGas.Presentation

variable {R : Type} [CommRing R] (P : Presentation R)

theorem proj_surj : Function.Surjective P.proj := by
  intro h
  exact Quotient.mk_surjective h

theorem proj_eq (x y : P.Cycle) : P.proj x = P.proj y ↔ ∃ z, P.bd z = x - y := by
  constructor
  · intro h
    have hz : P.proj (x - y) = 0 := by rw [map_sub, h, sub_self]
    have hm := (P.proj_zero_iff (x - y)).mp hz
    exact LinearMap.mem_range.mp hm
  · rintro ⟨z, hz⟩
    have hm : x - y ∈ P.B := LinearMap.mem_range.mpr ⟨z, hz⟩
    have hz0 := (P.proj_zero_iff (x - y)).mpr hm
    have : P.proj x - P.proj y = 0 := by simpa [map_sub] using hz0
    exact sub_eq_zero.mp this

def descend {A : Type} [AddCommGroup A] [Module R A]
    (f : P.Cycle →ₗ[R] A) (hf : ∀ y, f (P.bd y) = 0) : P.H →ₗ[R] A :=
  P.B.liftQ f (by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (hf y))

theorem descend_proj {A : Type} [AddCommGroup A] [Module R A]
    (f : P.Cycle →ₗ[R] A) (hf : ∀ y, f (P.bd y) = 0) (x : P.Cycle) :
    P.descend f hf (P.proj x) = f x := by
  rfl

end PolymerGas.Presentation
