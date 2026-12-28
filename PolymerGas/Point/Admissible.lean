import PolymerGas.Point.Marks

/-! Any nonzero grouped summand admits a unique encoding by a locally legal marked field. -/

namespace PolymerGas.Point
open Quantum
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (σ : X.Col ((0:ℤ)+1+1))

abbrev Data := X.Col ((0:ℤ)+1+1) × X.Col 0 × Finset (X.cell ((0:ℤ)+1)) × Powers X

def readField (x : Field X) : Data X := (flux X x,labels X x,edgesOf X x,powersOf X x)

omit [NeZero N] in
theorem read_injective : Function.Injective (fun x : {x : Field X // Legal X x} => readField X x.val) := by
  intro x y he
  have hh := congrArg (fun z : Data X => encode X z.2.1 z.2.2.1 z.1 z.2.2.2) he
  simp only [readField,encode_recover X x.val x.property.shape,encode_recover X y.val y.property.shape] at hh
  exact Subtype.ext hh

omit [NeZero N] in
theorem encode_powers (p : Powers X) (h : ∀ b, b ∉ E → p.1 b = 0 ∧ p.2 b = 0) :
    powersOf X (encode X l E σ p) = p := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · by_cases hb : b ∈ E
    · simp [powersOf,encode,hb]
    · simp [powersOf,encode,hb,(h b hb).1]
  · by_cases hb : b ∈ E
    · simp [powersOf,encode,hb]
    · simp [powersOf,encode,hb,(h b hb).2]

theorem grouped_support (M : ℕ) [NeZero M] (p : Powers X)
    (h : grouped X β J K g f l E σ M p ≠ 0) :
    ∀ b, b ∉ E → p.1 b = 0 ∧ p.2 b = 0 := by
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hu
  · next hp =>
    unfold fixedWeight at hu
    split at hu
    · next he =>
      rw [← hp,← he.2]
      exact fun _ hb => outside_active X u hb
    · exact (hu rfl).elim
  · exact (hu rfl).elim

theorem admissible (M : ℕ) [NeZero M] (p : Powers X)
    (h : grouped X β J K g f l E σ M p * fiberTrace X 0 σ p.1 p.2 l ≠ 0) :
    ∃ x : {x : Field X // Legal X x}, readField X x.val = (σ,l,E,p) := by
  have hh := left_ne_zero_of_mul h
  have ht := right_ne_zero_of_mul h
  have hp := encode_powers X l E σ p (grouped_support X β J K g f l E σ M p hh)
  have he : σ ∈ LinearMap.range (X.d ((0:ℤ)+1)) := by
    by_contra hn
    exact ht (fiber_empty X 0 _ _ _ σ hn)
  have hx : p.1 = X.d 0 l := by
    by_contra hn
    exact ht (fiber_vanish X 0 σ _ _ _ (.inl (sub_ne_zero.mpr hn)))
  have hn : p.2 ∈ LinearMap.range (X.boundary ((0:ℤ)+1)) := by
    by_contra hh'
    exact ht (fiber_vanish X 0 σ _ _ _ (.inr hh'))
  refine ⟨⟨encode X l E σ p,encode_ok X l E σ p,?_,?_,?_⟩,?_⟩
  · rw [hp]
    exact hx
  · obtain ⟨z,hz⟩ := hn
    rw [hp,← hz]
    exact X.boundary_boundary 0 z
  · change X.d ((0:ℤ)+1+1) σ = 0
    obtain ⟨z,hz⟩ := he
    rw [← hz]
    exact X.d_d ((0:ℤ)+1) z
  · simp only [readField,encode_edges,hp]
    rfl

end
end PolymerGas.Point
