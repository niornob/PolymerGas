import PolymerGas.Thermal.MarkedGrid
import PolymerGas.Thermal.Events

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
variable {X p} {M : ℕ} [NeZero M] (G : ZMod M → Slice X p)

def readCut (m : Col X (p+1) M) (e : Col X p M) : X.Col p × X.Col (p+1+1) :=
  (fun a => e (.inr (0,a)),fun c => m (.inl (0,c)))

def rawWeight (m : Col X (p+1) M) (e : Col X p M) :=
  (∏ c, gridW G c (m c)) * (∏ i, Gas.coeff (gridV G i) (e i)) * Gas.Xi (D X p M) 0 0 m e

def rawSum (E : Set (X.Col p × X.Col (p+1+1))) :=
  ∑ m : Col X (p+1) M, ∑ e : Col X p M, if readCut m e ∈ E then rawWeight G m e else 0

theorem raw_univ : rawSum G Set.univ = gridZ G := by
  simpa only [rawSum,Set.mem_univ,if_true,rawWeight,gridZ] using
    (Gas.raw_expansion (D X p M) (gridW G) (gridV G) 0 0).symm

theorem raw_split (E : Set (X.Col p × X.Col (p+1+1))) :
    rawSum G E = ∑ a, ∑ b, if (a,b) ∈ E then rawSum G {(a,b)} else 0 := by
  let f (z : X.Col p × X.Col (p+1+1)) (m : Col X (p+1) M) (e : Col X p M) :=
    if readCut m e = z then rawWeight G m e else 0
  have hh (z : X.Col p × X.Col (p+1+1)) :
      (if z ∈ E then rawSum G {z} else 0) =
        ∑ m, ∑ e, if z ∈ E then f z m e else 0 := by
    by_cases h : z ∈ E <;> simp [h,rawSum,f]
  conv_rhs => rw [← Fintype.sum_prod_type (fun z => if z ∈ E then rawSum G {z} else 0)]
  simp_rw [hh]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (readCut m e)]
  · simp [f]
  · intro z _ h
    simp [f,Ne.symm h]
  · simp

end
end PolymerGas.Thermal
