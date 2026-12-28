import PolymerGas.Point.Histories

/-! An active edge sees its own history and the stars incident on it. Inactive edges have unit phase. -/

namespace PolymerGas.Point
open Quantum Cubical ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (u : ZMod M → Layer X)

def edgePhase (b : X.cell ((0:ℤ)+1)) :=
  ∏ i : ZMod M, stdAddChar ((-arc (shifts X u) i b) * exponent (u i).2.2 b)

theorem inactive_phase (b : X.cell ((0:ℤ)+1)) (h : b ∉ active X u) :
    edgePhase X u b = 1 := by
  rw [mem_active,not_not] at h
  have he (i) : (u i).2.2 b = none := congrFun h (.inr i)
  simp [edgePhase,exponent,he,power]

theorem ordering_edges : orderingPhase X u = ∏ b ∈ active X u, edgePhase X u b := by
  rw [Finset.prod_subset (Finset.subset_univ (active X u)) (fun b _ h => inactive_phase X u b h)]
  simp only [orderingPhase,dotProduct,Gas.char_sum,Pi.neg_apply,edgePhase]
  exact Finset.prod_comm

theorem phase_local (v : ZMod M → Layer X) (b : X.cell ((0:ℤ)+1))
    (he : edgeAt X u b = edgeAt X v b)
    (hs : ∀ a, X.bd 0 a b ≠ 0 → starAt X u a = starAt X v a) :
    edgePhase X u b = edgePhase X v b := by
  have hx (j) : (u j).2.1 b = (v j).2.1 b := congrFun he (.inl j)
  have hz (j) : (u j).2.2 b = (v j).2.2 b := congrFun he (.inr j)
  have hd (j) : X.d 0 (u j).1 b = X.d 0 (v j).1 b := by
    rw [Cellular.d_apply,Cellular.d_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : X.bd 0 a b = 0
    · simp [h]
    · exact congrArg (X.bd 0 a b * ·) (congrFun (hs a h) j)
  simp only [edgePhase,arc,Finset.sum_apply,shifts,jump,Pi.sub_apply,hd,exponent,hx,hz]

omit [NeZero N] [NeZero M] in
theorem drift_local (v : ZMod M → Layer X) (c : X.cell ((0:ℤ)+1+1))
    (he : ∀ b, X.bd ((0:ℤ)+1) b c ≠ 0 → edgeAt X u b = edgeAt X v b) (i : ZMod M) :
    drift X u i c = drift X v i c := by
  rw [drift,drift,Cellular.d_apply,Cellular.d_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : X.bd ((0:ℤ)+1) b c = 0
  · rw [hb,zero_mul,zero_mul]
  have hx (j) : (u j).2.1 b = (v j).2.1 b := congrFun (he b hb) (.inl j)
  simp only [arc,Finset.sum_apply,exponent,hx]

end
end PolymerGas.Point
