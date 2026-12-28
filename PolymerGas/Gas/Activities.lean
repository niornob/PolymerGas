import PolymerGas.Gas.Components
import PolymerGas.Gas.Local

/-! Local activities for the two species. -/

namespace PolymerGas.Gas
open scoped Classical
noncomputable section

theorem single_factor {I R : Type} [AddCommMonoid R] (s : Finset I) (x : I → R)
    (g : R → ℂ) (h0 : g 0 = 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i ≠ 0 → x j ≠ 0 → i = j) :
    g (∑ i ∈ s, x i) = ∏ i ∈ s, g (x i) := by
  by_cases hs : ∃ i ∈ s, x i ≠ 0
  · obtain ⟨i, hi, hxi⟩ := hs
    have hz (j) (hj : j ∈ s) (hji : j ≠ i) : x j = 0 := by
      by_contra hn
      exact hji (h j hj i hi hn hxi)
    rw [Finset.sum_eq_single_of_mem i hi hz, Finset.prod_eq_single_of_mem i hi]
    exact fun j hj hji => by rw [hz j hj hji, h0]
  · push Not at hs
    rw [Finset.sum_eq_zero hs, h0]
    exact (Finset.prod_eq_one fun i hi => by rw [hs i hi, h0]).symm

variable {I J R : Type} [Fintype I] [CommRing R] {G : Contact I} {A : Matrix J I R}

def weight (g : I → R → ℂ) (x : I → R) : ℂ := ∏ i, g i (x i)

theorem weight_support [DecidableEq R] (g : I → R → ℂ) (h0 : ∀ i, g i 0 = 1) (x : I → R) :
    weight g x = ∏ i with x i ≠ 0, g i (x i) := by
  unfold weight
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hx : x i = 0 := by simpa [hi] using hn
  rw [hx, h0]

theorem weight_family (g : I → R → ℂ) (h0 : ∀ i, g i 0 = 1) (s : G.Family A) :
    weight g (Contact.assemble s).val = ∏ a ∈ s.val, weight g a.val := by
  unfold weight
  rw [Finset.prod_comm (s := s.val)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Contact.assemble_apply]
  exact single_factor s.val (fun a => a.val i) (g i) (h0 i) (Contact.unique_at s i)

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (Y : Dual X) (p : ℤ)
    (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)

omit [NeZero N] in
theorem wtM_dual (x : Y.Col (p+1+1)) :
    wtM W (Y.vartheta (p+1+1) x) =
      weight (fun i => magnetic (W (Y.θ (p+1+1) i))) x := by
  symm
  apply Fintype.prod_equiv (Y.θ (p+1+1))
  intro i
  rw [Dual.vartheta_apply, Equiv.symm_apply_apply]

omit [NeZero N] in
theorem wtM_support (hw : ∀ i, W i 0 ≠ 0) (x : Y.Col (p+1+1)) :
    wtM W (Y.vartheta (p+1+1) x) =
      ∏ i with x i ≠ 0, magnetic (W (Y.θ (p+1+1) i)) (x i) := by
  rw [wtM_dual]
  exact weight_support (fun i => magnetic (W (Y.θ (p+1+1) i)))
    (fun i => magnetic_zero _ (hw _)) x

theorem wtE_support (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) (x : X.Col (p+1)) :
    wtE V x = ∏ i with x i ≠ 0, electric (V i) (x i) :=
  weight_support (fun i => electric (V i)) (fun i => electric_zero _ (hv i)) x

omit [NeZero N] in
theorem wtM_family {H : Contact (Y.cell (p+1+1))} (hw : ∀ i, W i 0 ≠ 0)
    (s : H.Family (Y.bd (p+1+1))) :
    wtM W (Y.vartheta (p+1+1) (Contact.assemble s).val) =
      ∏ a ∈ s.val, wtM W (Y.vartheta (p+1+1) a.val) := by
  simp_rw [wtM_dual]
  exact weight_family (fun i => magnetic (W (Y.θ (p+1+1) i)))
    (fun i => magnetic_zero _ (hw _)) s

theorem wtE_family {H : Contact (X.cell (p+1))} (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0)
    (s : H.Family (X.bd p)) :
    wtE V (Contact.assemble s).val = ∏ a ∈ s.val, wtE V a.val :=
  weight_family (fun i => electric (V i)) (fun i => electric_zero _ (hv i)) s

end
end PolymerGas.Gas
