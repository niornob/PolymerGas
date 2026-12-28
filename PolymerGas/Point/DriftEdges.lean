import PolymerGas.Point.FacePowers
import PolymerGas.Point.Ordering

/-! At an active edge the plaquette phase sees only that edge's shifts and incident face powers. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix Cubical
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N))
    (u : ZMod M → Layer X) (v : FacePowers X M)

def driftEdge (b : X.cell ((0:ℤ)+1)) :=
  ∏ i : ZMod M, stdAddChar (arc (fun j => exponent (u j).2.1) i b *
    X.boundary (0+1) (v i) b)

theorem drift_norm : ‖driftPhase X u v‖ = 1 := by
  simp [driftPhase,norm_prod,AddChar.norm_apply]

theorem drift_inactive (b : X.cell ((0:ℤ)+1)) (h : b ∉ active X u) :
    driftEdge X u v b = 1 := by
  rw [mem_active,not_not] at h
  have he (i) : (u i).2.1 b = none := congrFun h (.inl i)
  simp [driftEdge,arc,Finset.sum_apply,exponent,he,power]

theorem drift_edges : driftPhase X u v = ∏ b ∈ active X u, driftEdge X u v b := by
  rw [Finset.prod_subset (Finset.subset_univ (active X u)) (fun b _ h => drift_inactive X u v b h)]
  simp only [driftPhase,drift,Cellular.stokes]
  simp only [dotProduct,Gas.char_sum,driftEdge]
  exact Finset.prod_comm

theorem drift_edge_local (w : ZMod M → Layer X) (r : FacePowers X M)
    (b : X.cell ((0:ℤ)+1)) (he : edgeAt X u b = edgeAt X w b)
    (hv : ∀ c, X.bd (0+1) b c ≠ 0 → ∀ i, v i c = r i c) :
    driftEdge X u v b = driftEdge X w r b := by
  have hx (j) : (u j).2.1 b = (w j).2.1 b := congrFun he (.inl j)
  have hc (i) : X.boundary (0+1) (v i) b = X.boundary (0+1) (r i) b := by
    rw [Cellular.boundary_apply,Cellular.boundary_apply]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : X.bd (0+1) b c = 0
    · rw [h,zero_mul,zero_mul]
    · rw [hv c h]
  simp only [driftEdge,arc,Finset.sum_apply,exponent,hx,hc]

end
end PolymerGas.Point
