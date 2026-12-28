import PolymerGas.Duality.Raw

/-! Relabel the dual coordinates by the cell pairing, including both backgrounds. -/

namespace PolymerGas.Duality
open Gas Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    (Y : Dual X) (p : ℤ)
    (W : X.cell (p+1) → ZMod N → ℂ) (V : X.cell p → ZMod N → ℂ)
    (q : Y.Col (p+1)) (r : X.Col p)

def checkW (i : Y.cell p) (x : ZMod N) : ℂ := Fourier.transform N (V (Y.θ p i)) (-x)

def checkV (c : Y.cell (p+1)) (x : ZMod N) : ℂ :=
  Fourier.transform N (W (Y.θ (p+1) c)) x

omit [NeZero N] in
theorem paired_dot (x y : Y.Col p) :
    Y.vartheta p x ⬝ᵥ Y.vartheta p y = x ⬝ᵥ y := by
  symm
  exact Fintype.sum_equiv (Y.θ p) _ _ fun i => by
    simp [Dual.vartheta_apply]

omit [NeZero N] in
theorem paired_weight (w : X.cell p → ZMod N → ℂ) (x : Y.Col p) :
    (∏ i, w i (Y.vartheta p x i)) = ∏ j, w (Y.θ p j) (x j) := by
  symm
  exact Fintype.prod_equiv (Y.θ p) _ _ fun j => by
    simp [Dual.vartheta_apply]

theorem paired_partition :
    partition (X.boundary p) (reflected V) (forward W) r (Y.vartheta (p+1) q) =
      partition (Y.d p) (checkW Y p V) (checkV Y p W) ((Y.vartheta p).symm r) q := by
  symm
  apply Fintype.sum_equiv (Y.vartheta (p+1)).toEquiv
  intro y
  change _ = ZMod.stdAddChar (Y.vartheta (p+1) y ⬝ᵥ Y.vartheta (p+1) q) *
    (∏ i, reflected V i ((X.boundary p (Y.vartheta (p+1) y) + r) i)) *
    ∏ j, forward W j (Y.vartheta (p+1) y j)
  have he : X.boundary p (Y.vartheta (p+1) y) + r =
      Y.vartheta p (Y.d p y + (Y.vartheta p).symm r) := by
    rw [map_add, Dual.map_d, LinearEquiv.apply_symm_apply]
  rw [paired_dot, he, paired_weight, paired_weight]
  rfl

theorem paired_prefactor :
    prefactor (reflected V) (forward W) = prefactor (checkW Y p V) (checkV Y p W) := by
  unfold prefactor
  congr 1
  · exact (Fintype.prod_equiv (Y.θ p) _ _ fun _ => rfl).symm
  · exact (Fintype.prod_equiv (Y.θ (p+1)) _ _ fun _ => rfl).symm

omit [NeZero N] in
theorem paired_kernel :
    Nat.card (LinearMap.ker (X.boundary p)) = Nat.card (LinearMap.ker (Y.d p)) := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Y.vartheta (p+1)).toEquiv ?_
  intro y
  change Y.d p y = 0 ↔ X.boundary p (Y.vartheta (p+1) y) = 0
  rw [← Dual.map_d, map_eq_zero_iff _ (Y.vartheta p).injective]

/-- Proposition 5.1(i), with arbitrary local weights and arbitrary columns. -/
theorem raw_duality :
    partition (X.d p) W V (Y.vartheta (p+1) q) r / scale N (X.cell p) =
      partition (Y.d p) (checkW Y p V) (checkV Y p W) ((Y.vartheta p).symm r) q / scale N (Y.cell (p+1)) := by
  rw [raw (X.d p) (X.boundary p) W V _ _ (X.stokes p), paired_partition]
  simp only [scale, Fintype.card_congr (Y.θ (p+1))]

end
end PolymerGas.Duality
