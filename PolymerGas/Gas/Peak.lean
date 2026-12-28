import PolymerGas.Gas.Activities

/-! The maximum over nonzero labels, with zero for the empty set. -/

namespace PolymerGas.Gas
open scoped Classical
noncomputable section

variable {I R : Type} [Fintype I] [CommRing R] [Fintype R] [DecidableEq R]

def peak (g : I → R → ℂ) : ℝ :=
  (insert 0 ((Finset.univ.product Finset.univ).image fun p : I × R =>
    if p.2 ≠ 0 then ‖g p.1 p.2‖ else 0)).max' (by simp)

theorem peak_nonneg (g : I → R → ℂ) : 0 ≤ peak g := by
  unfold peak
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

theorem le_peak (g : I → R → ℂ) (i : I) (r : R) (hr : r ≠ 0) :
    ‖g i r‖ ≤ peak g := by
  unfold peak
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_image]
  exact ⟨(i, r), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [hr]⟩

theorem weight_le_peak (g : I → R → ℂ) (h0 : ∀ i, g i 0 = 1) (x : I → R) :
    ‖weight g x‖ ≤ peak g ^ (Finset.univ.filter (fun i => x i ≠ 0)).card := by
  rw [weight_support g h0 x]
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun i hi => le_peak g i (x i) (Finset.mem_filter.mp hi).2

theorem peak_empty [IsEmpty I] (g : I → R → ℂ) : peak g = 0 := by
  simp [peak]

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
  (Y : Dual X) (p : ℤ)
  (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)

theorem wtM_le_peak (hw : ∀ i, W i 0 ≠ 0) (x : Y.Col (p+1+1)) :
    ‖wtM W (Y.vartheta (p+1+1) x)‖ ≤
      peak (fun i => magnetic (W i)) ^ (Finset.univ.filter fun i => x i ≠ 0).card := by
  rw [wtM_support Y p W hw x, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    fun i hi => le_peak (fun j => magnetic (W j)) _ _ (Finset.mem_filter.mp hi).2

theorem wtE_le_peak (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) (x : X.Col (p+1)) :
    ‖wtE V x‖ ≤ peak (fun i => electric (V i)) ^ (Finset.univ.filter fun i => x i ≠ 0).card :=
  weight_le_peak (fun i => electric (V i)) (fun i => electric_zero _ (hv i)) x

end
end PolymerGas.Gas
