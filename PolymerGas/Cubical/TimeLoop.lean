import PolymerGas.Cubical.Obstruction

/-! A vertical loop at a single vertex realizes one unit of winding. -/
namespace PolymerGas.Cubical
open Matrix Spacetime
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {M : ℕ} [NeZero M] {d L : ℕ} [NeZero L]

def timeLoop (X : Cellular R) (q : ℤ) (M : ℕ) (a : X.cell q) : Spacetime.Col X q M :=
  levels X q 0 (fun _ b => if b = a then 1 else 0)

theorem timeLoop_pair (X : Cellular R) (q : ℤ) (a : X.cell q) (w : Spacetime.Col X q M) :
    w ⬝ᵥ timeLoop X q M a = ∑ i, w (.inr (i,a)) := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [timeLoop, levels, Spacetime.assemble]

theorem timeLoop_cycle (X : Cellular R) (p q : ℤ) (h : q = p+1)
    (hd : ∀ f, X.d p f = 0) (a : X.cell q) :
    previousBoundary (product X M) p q h (timeLoop X q M a) = 0 := by
  subst q
  change (product X M).boundary p (timeLoop X (p+1) M a) = 0
  funext b
  let f : (product X M).Col p := Pi.single b 1
  have he := (product X M).stokes p f (timeLoop X (p+1) M a)
  rw [product_d, timeLoop_pair] at he
  have hs : ∑ i : ZMod M, f (.inl (i+1,a)) = ∑ i : ZMod M, f (.inl (i,a)) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  simp only [D_vertical, hd, Pi.zero_apply, zero_add, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hs, sub_self, mul_zero] at he
  unfold f at he
  rw [single_one_dotProduct] at he
  exact he.symm

omit [NeZero M] in
theorem timeLoop_inside (B : Box d L) (a : Cell d L 0) (ha : InBox B 0 a) :
    Supported (whole (torus R d L) (InBox B) 0 M) (timeLoop (torus R d L) 0 M a) := by
  rintro (⟨i,b⟩ | ⟨i,b⟩) hb
  · exact (hb rfl).elim
  · by_cases h : b = a
    · subst b; exact ⟨trivial,ha⟩
    exact (hb (if_neg h)).elim

theorem timeLoop_not_boundary [Nontrivial R] (a : Cell d L 0)
    (y : Spacetime.Col (torus R d L) 1 M) :
    (product (torus R d L) M).boundary 0 y ≠ timeLoop (torus R d L) 0 M a := by
  intro hy
  have he := (product (torus R d L) M).stokes 0 (timeCut R d L M) y
  rw [timeCut_closed, zero_dotProduct, hy, timeLoop_pair] at he
  simp [timeCut, levels, Spacetime.assemble] at he

end
end PolymerGas.Cubical
