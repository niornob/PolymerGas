import PolymerGas.Thermal.ReadCut
import PolymerGas.Activity.Regroup
import PolymerGas.Gas.Closed
import PolymerGas.Geometry.Product

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime Gas
open scoped Classical
noncomputable section

variable {N M k : ℕ} [NeZero N] [NeZero M] {X : Cellular (ZMod N)}
    (G : ZMod M → Slice X (k+1))
    (E : Set (X.Col ((k:ℤ)+1) × X.Col ((k:ℤ)+1+1+1)))

def gridFactor := prefactor (gridW G) (gridV G) *
  (Nat.card (LinearMap.ker ((product X M).d ((k:ℤ)+1))) : ℂ)

/-- Both homology constraints apply to the total chains. The test only
restricts the two labels on the cut. -/
def closedSum :=
  ∑ m : magneticClass (productDual X M) k 0, ∑ e : electricClass (product X M) k 0,
    if readCut (p := k+1) (X := X) (M := M) m.val e.val ∈ E then
      wtM (gridW G) m.val * wtE (gridV G) e.val *
        stdAddChar (-(((productDual X M).intersections k).canonical
          (magneticDiff (productDual X M) k 0 m) (electricDiff (product X M) k 0 e)))
    else 0

def RegularGrid {p : ℕ} (H : ZMod M → Slice X p) : Prop :=
  (∀ c, gridW H c 0 ≠ 0) ∧ ∀ i, Fourier.transform N (gridV H i) 0 ≠ 0

theorem gridFactor_ne (h : RegularGrid G) : gridFactor G ≠ 0 :=
  mul_ne_zero (prefactor_ne_zero _ _ h.1 h.2) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem raw_factor (h : RegularGrid G) (m : Col X ((↑(k+1:ℕ):ℤ)+1) M)
    (e : Col X (↑(k+1:ℕ)) M) :
    rawWeight G m e = prefactor (gridW G) (gridV G) *
      (wtM (gridW G) m * wtE (gridV G) e *
        Xi ((product X M).d ((k:ℤ)+1)) 0 0 (by exact m) (by exact e)) := by
  have hw : (∏ c, gridW G c (m c)) = (∏ c, gridW G c 0) * wtM (gridW G) m := by
    rw [wtM,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold Gas.magnetic
    have := h.1 c
    field_simp
  have hv : (∏ i, coeff (gridV G i) (e i)) = (∏ i, coeff (gridV G i) 0) * wtE (gridV G) e := by
    rw [wtE,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => coeff_factor _ (h.2 i) _
  have hd : ⇑((product X M).d ((k:ℤ)+1)) = D X ((k:ℤ)+1) M :=
    funext (product_d _ _ _)
  have hx : Xi (D X (↑(k+1:ℕ)) M) 0 0 m e =
      Xi ((product X M).d ((k:ℤ)+1)) 0 0 (by exact m) (by exact e) := by
    rw [hd]
    unfold Xi
    refine Activity.total_congr fun φ => ?_
    rfl
  rw [rawWeight,hw,hv,prefactor,hx]
  ring

theorem closed_cut (h : RegularGrid G) : rawSum G E = gridFactor G * closedSum G E := by
  rw [rawSum,closedSum]
  simp_rw [Finset.mul_sum]
  trans ∑ m : (productDual X M).Col ((k:ℤ)+1+1), ∑ e : (product X M).Col ((k:ℤ)+1),
    if readCut (X := X) (p := k+1) (M := M) m e ∈ E then rawWeight G m e else 0
  · exact Activity.total_congr fun m => Activity.total_congr fun e => rfl
  apply Finset.sum_congr_set (magneticClass (productDual X M) k 0)
  · intro m hm
    apply Finset.sum_congr_set (electricClass (product X M) k 0)
    · intro e he
      erw [raw_factor G h, Xi_linking (productDual X M) k 0 0 ⟨m,hm⟩ ⟨e,he⟩]
      unfold gridFactor
      split <;> ring
    · intro e he
      rw [raw_factor G h,Xi_electric_zero _ _ ((product X M).stokes ((k:ℤ)+1)) _ _ _ _ he]
      simp
  · intro m hm
    have hn := mt (magnetic_solvable (productDual X M) k 0 m).mp hm
    apply Finset.sum_eq_zero
    intro e _
    erw [raw_factor G h,Xi_empty _ _ _ _ _ hn]
    simp

end
end PolymerGas.Thermal
