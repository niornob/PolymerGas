import PolymerGas.Thermal.BandSpan
import PolymerGas.Activity.PhysicalKP

/-! Time bands include both the chain and its chosen filling.
The size bound accommodates any choice satisfying filling_local. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {G : Grid X D L} {T : TimeBlocks M m} {d : Bool} {p q : ℤ}

def fillingBand (hp : 1 < p+1+1) (x : Small G T d p) : Set (ZMod m) :=
  {b | (∃ i, x.val i ≠ 0 ∧ block (G.address T d i) = b) ∨
       (∃ j, filling hp x j ≠ 0 ∧ block (G.address T d j) = b)}

theorem band_nonempty (hp : 1 < p+1+1) (x : Small G T d p) :
    (fillingBand hp x).Nonempty := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp x.property.2.1
  exact ⟨_,Or.inl ⟨i,hi,rfl⟩⟩

theorem band_width (hp : 1 < p+1+1) (x : Small G T d p) :
    ∀ i ∈ fillingBand hp x, ∀ j ∈ fillingBand hp x, Span (2*(supp x).card+3) i j := by
  obtain ⟨B,W,hw,hb,hx,hy,_⟩ := filling_local hp x
  rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) _ (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact (zone_span T d G hw hb (hx i hi) (hx j hj)).1
  · exact (zone_span T d G hw hb (hx i hi) (hy j hj)).1
  · exact (zone_span T d G hw hb (hy i hi) (hx j hj)).1
  · exact (zone_span T d G hw hb (hy i hi) (hy j hj)).1

theorem band_contact (hp : 1 < p+1+1) (x y : Small G T d p)
    (h : ¬ Activity.separated x y) : AdjacentBands (fillingBand hp x) (fillingBand hp y) := by
  unfold Activity.separated Contact.Apart at h
  push Not at h
  obtain ⟨i,j,hi,hj,hc⟩ := h
  exact ⟨_,Or.inl ⟨i,hi,rfl⟩,_,Or.inl ⟨j,hj,rfl⟩,span_near hc.1⟩

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)

theorem band_phase (x : Electric T N D L p) (y : Magnetic T N D L q)
    (he : pairPhase h hp x y ≠ 1) :
    AdjacentBands (fillingBand hp x) (fillingBand hq y) := by
  obtain ⟨i,hi,hj⟩ := phase_hit (unpair h y.val) (filling hp x) he
  exact ⟨_,Or.inr ⟨i,hj,rfl⟩,_,Or.inl ⟨_,unpair_ne h y.val i hi,(crossing T h i).1.symm⟩,
    Span.refl _ _⟩

def labelBand : Labels T N D L p q → Set (ZMod m) :=
  Sum.elim (fillingBand hp) (fillingBand hq)

theorem kernel_bands (x y : Labels T N D L p q) (he : pairKernel h hp T N L x y ≠ 0) :
    AdjacentBands (labelBand hp hq x) (labelBand hp hq y) := by
  rcases x with x|x <;> rcases y with y|y
  · exact band_contact hp x y (fun hs => he (by simp [pairKernel,zeta,hs]))
  · exact band_phase h hp hq x y (sub_ne_zero.mp he)
  · exact (band_phase h hp hq y x (sub_ne_zero.mp he)).flip
  · exact band_contact hq x y (fun hs => he (by simp [pairKernel,zeta,hs]))

end
end PolymerGas.Thermal
