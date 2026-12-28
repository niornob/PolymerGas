import PolymerGas.Point.SquareIndex

/-! The normalized two-dimensional trace is the hard-core partition function of connected square profiles. -/

namespace PolymerGas.Point
open Gas Cubical Quantum Cluster
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem square_weight_zero {z : Profile N 2 L} (hz : ¬ Propagates z) :
    squareWeight β J K g f M z = 0 :=
  by_contra fun hn => hz (square_propagates β J K g f M z hn)

omit [NeZero N] in
theorem square_empty_propagates : Propagates (squareEmpty N L) := by
  intro b _
  simp [squareEmpty]

theorem square_multiplicative (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c) :
    SquareMultiplicative (squareWeight β J K g f M) := by
  intro x y ha
  by_cases hp : Propagates x ∧ Propagates y
  · have hh := double_pair (torus (ZMod N) 2 L) β J K g f M _ _
      (spatial_local N 2 L) (square_encode_apart ha)
    rw [← square_encode_add ha hp.1 hp.2,← square_encode_zero (N := N) (L := L),
      ← square_index _ _ _ _ _ _ x hp.1,← square_index _ _ _ _ _ _ y hp.2,
      ← square_index _ _ _ _ _ _ _ ((propagate_add ha).mpr hp),
      ← square_index _ _ _ _ _ _ _ square_empty_propagates,
      square_vacuum _ _ _ _ _ _ hb hj hk,mul_one] at hh
    exact hh.symm
  · rw [square_weight_zero _ _ _ _ _ _ (mt (propagate_add ha).mp hp)]
    by_cases hx : Propagates x
    · rw [square_weight_zero _ _ _ _ _ _ (show ¬ Propagates y from fun hy => hp ⟨hx,hy⟩),mul_zero]
    · rw [square_weight_zero _ _ _ _ _ _ hx,zero_mul]

theorem square_gas_trace (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c) :
    Matrix.trace ((transfer (torus (ZMod N) 2 L) 0 (↑(β/M : ℝ))
      (fun a => J a) (fun c => K c) g f)^M) / doubleFactor (torus (ZMod N) 2 L) β J K =
    partition squareKernel (squareActivity β J K g f M) :=
  square_trace_of_multiplicative β J K g f M hb hj hk
    (square_multiplicative β J K g f M hb hj hk)

end
end PolymerGas.Point
