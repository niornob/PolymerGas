import PolymerGas.Pressure.SplitWaves

/-! Reindex the diagonal score using the incidence rows of retained interactions.
Deleted checks require no equality of incidence data. -/

namespace PolymerGas.Pressure
open Matrix Quantum
open scoped Classical
noncomputable section

variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {N : ℕ} [NeZero N] {A D : Type} [Fintype A] [Fintype D]

omit [NeZero N] in
theorem split_row (e : B × J ≃ I) (b : B) (r : I → ZMod N) (t : J → ZMod N)
    (h : ∀ c j, r (e (c,j)) = if c = b then t j else 0) (x : I → ZMod N) :
    ∑ i, r i * x i = ∑ j, t j * splitConfig e N x b j := by
  rw [← e.sum_comp (fun i => r i * x i),Fintype.sum_prod_type]
  simp [h,ite_mul,splitConfig]

theorem split_score (e : B × J ≃ I) (a : B × D ≃ A)
    (K : A → ℂ) (k : D → ℂ) (f : I → ZMod N → ℂ) (g : J → ZMod N → ℂ)
    (r : A → I → ZMod N) (t : D → J → ZMod N)
    (hk : ∀ b y, K (a (b,y)) = k y)
    (hf : ∀ b j, f (e (b,j)) = g j)
    (hr : ∀ b y, k y ≠ 0 → ∀ c j, r (a (b,y)) (e (c,j)) = if c = b then t y j else 0)
    (x : I → ZMod N) :
    score K f (fun y => ∑ i, r y i * x i) x =
      ∑ b, score k g (fun y => ∑ j, t y j * splitConfig e N x b j) (splitConfig e N x b) := by
  simp only [score,Finset.sum_add_distrib]
  congr 1
  · rw [← a.sum_comp (fun y => K y * delta (∑ i, r y i * x i)),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hk]
    by_cases h : k y = 0
    · simp [h]
    · rw [split_row e b _ _ (hr b y h)]
  · rw [← e.sum_comp (fun i => modes (f i) (x i)),Fintype.sum_prod_type]
    simp only [hf]
    rfl

end
end PolymerGas.Pressure
